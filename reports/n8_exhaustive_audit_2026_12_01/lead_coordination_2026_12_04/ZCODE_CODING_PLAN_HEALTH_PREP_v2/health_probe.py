#!/usr/bin/env python3
"""One-request Z.ai Coding Plan READY check. Verified certifi CA bundle; one corrected request only."""
import http.client
import json
import ssl
import certifi
import sys
from pathlib import Path

CONFIG = Path("/Users/trentpalelei/.zcode/v2/provider_config.json")
HOST = "api.z.ai"
PATH = "/api/anthropic/v1/messages"
MODEL = "GLM-5.3"
PROMPT = "Reply exactly READY"
MAX_TOKENS = 256
TIMEOUT_SECONDS = 30


def emit(payload):
    sys.stdout.write(json.dumps(payload, separators=(",", ":")) + "\n")


def no_send(error_type):
    emit({"http_status": None, "error_type": error_type, "request_sent": False})


def main():
    try:
        root = json.loads(CONFIG.read_text(encoding="utf-8"))
        rules = root["config"]["providerConfigRules"]["providerRules"]
        matches = [row for row in rules if row.get("providerId") == "zai-api"]
        if len(matches) != 1:
            return no_send("ProfileValidationError")
        row = matches[0]
        cfg = row.get("config") or {}
        access = cfg.get("access") or {}
        api = cfg.get("api") or {}
        if row.get("providerName") != "Z.ai Coding Plan":
            return no_send("ProfileValidationError")
        if access.get("type") != "zhipu-coding-plan-api-key":
            return no_send("ProfileValidationError")
        if api.get("baseUrl") not in (None, ""):
            return no_send("ProfileValidationError")
        if api.get("type") not in (None, "anthropic-messages"):
            return no_send("ProfileValidationError")
        if MODEL not in (cfg.get("modelOrder") or []):
            return no_send("ModelValidationError")
        key = access.get("apiKey")
        if not isinstance(key, str) or not key:
            return no_send("CredentialUnavailable")
    except Exception as exc:
        return no_send(type(exc).__name__)

    body = json.dumps({
        "model": MODEL,
        "max_tokens": MAX_TOKENS,
        "messages": [{"role": "user", "content": PROMPT}],
    }, separators=(",", ":")).encode("utf-8")
    conn = None
    try:
        conn = http.client.HTTPSConnection(
            HOST, timeout=TIMEOUT_SECONDS, context=ssl.create_default_context(cafile=certifi.where())
        )
        conn.request("POST", PATH, body=body, headers={
            "x-api-key": key,
            "anthropic-version": "2023-06-01",
            "content-type": "application/json",
            "accept": "application/json",
        })
        response = conn.getresponse()
        status = response.status
        if not 200 <= status < 300:
            emit({"http_status": status, "error_type": "HTTPStatusError"})
            return
        raw = response.read(1_000_000)
        try:
            payload = json.loads(raw)
            text_blocks = [
                item.get("text", "")
                for item in payload.get("content", [])
                if isinstance(item, dict) and item.get("type") == "text"
            ]
            usage = payload.get("usage") or {}
            emit({
                "http_status": status,
                "model": payload.get("model"),
                "ready": any(text.strip() == "READY" for text in text_blocks),
                "input_tokens": usage.get("input_tokens"),
                "output_tokens": usage.get("output_tokens"),
            })
        except Exception as exc:
            emit({"http_status": status, "error_type": type(exc).__name__})
    except Exception as exc:
        emit({"http_status": None, "error_type": type(exc).__name__})
    finally:
        if conn is not None:
            conn.close()


if __name__ == "__main__":
    main()
