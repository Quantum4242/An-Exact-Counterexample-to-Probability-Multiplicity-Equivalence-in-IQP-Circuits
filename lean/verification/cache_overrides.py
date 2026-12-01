"""Print Lake package overrides for an already populated Mathlib checkout."""
import json
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
project = Path(__file__).resolve().parents[1]
lock = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
entries = []
for dep in lock["packages"]:
    name = dep["name"]
    directory = root if name == "mathlib" else root / ".lake" / "packages" / name
    if not (directory / dep["configFile"]).is_file():
        raise SystemExit(f"Missing package configuration in {directory}")
    entries.append(dict(name=name, scope="", type="path", inherited=False,
                        dir=str(directory), configFile=dep["configFile"],
                        manifestFile=dep["manifestFile"]))
print(json.dumps(dict(version="1.3.0", packages=entries), indent=2))
