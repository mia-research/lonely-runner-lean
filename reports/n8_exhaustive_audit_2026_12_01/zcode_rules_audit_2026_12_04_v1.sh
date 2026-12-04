#!/bin/zsh
# Run the workspace rules-auditor agent on each named draft. Usage:
#   zcode_rules_audit_2026_12_04_v1.sh <draft> [<draft> ...]
# Each draft is audited in its own fresh Claude Code session with tools Read, Grep, Glob only.
# The audit text is stored next to the draft as <draft-stem>.RULES_AUDIT.txt and echoed below.
# A draft whose audit file already exists is refused: audits are immutable records too.
setopt NO_NOMATCH
WS="/Users/trentpalelei/Desktop/Math Ex"
cd "$WS" || exit 2
pids=()
for draft in "$@"; do
  out="${draft%.txt}.RULES_AUDIT.txt"
  if [ -e "$out" ]; then echo "REFUSED (exists): $out"; continue; fi
  ( claude -p --agent rules-auditor --permission-mode dontAsk --tools Read,Grep,Glob --allowedTools Read,Grep,Glob \
      --strict-mcp-config --mcp-config '{"mcpServers":{}}' --output-format text < "$draft" > "$out" 2>/dev/null ) &
  pids+=($!)
done
for p in $pids; do wait $p; done
for draft in "$@"; do
  out="${draft%.txt}.RULES_AUDIT.txt"
  [ -e "$out" ] || continue
  print -r -- "=================== $(basename "$out")"
  sed -n '/^RULES AUDIT/,$p' "$out" | head -40
done
