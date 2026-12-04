"""Focused fixture: execute checker v4's actual receipt-path chooser."""
import ast
from pathlib import Path
import tempfile

source = Path(__file__).with_name('check_native_module_v4.py').read_text()
tree = ast.parse(source)
chooser = next(node for node in tree.body if isinstance(node, ast.FunctionDef)
               and node.name == 'choose_receipt_path')
namespace = {}
exec(compile(ast.Module(body=[chooser], type_ignores=[]), '<receipt chooser>', 'exec'), namespace)
choose = namespace['choose_receipt_path']

with tempfile.TemporaryDirectory() as directory:
    here = Path(directory)
    module = 'Fixture'
    paths = {v: here / f'{module}.check_{v}.json' for v in ('v1', 'v2', 'v3', 'v4')}
    for version in ('v4', 'v3', 'v2', 'v1'):
        paths[version].write_text('{}')
    assert choose(here, module) == paths['v4']
    paths['v4'].unlink()
    assert choose(here, module) == paths['v3']
    paths['v3'].unlink()
    assert choose(here, module) == paths['v2']
    paths['v2'].unlink()
    assert choose(here, module) == paths['v1']
print('PASS: v4 preference and v3/v2/v1 fallbacks')
