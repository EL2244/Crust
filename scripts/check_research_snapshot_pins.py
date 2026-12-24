"""Check the curated research snapshot against its pinned Git object identities."""
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]

def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])

def main():
    manifest = json.loads((ROOT / "research-snapshot-pins.json").read_text(encoding="utf-8"))
    expected = [{"path": "crypto-notes", "sha": manifest["selected_tree"]}] + manifest["retained_paths"]
    for entry in expected:
        actual = git("rev-parse", "HEAD:" + entry["path"]).decode().strip()
        if actual != entry["sha"]:
            raise SystemExit("Research pin mismatch: " + entry["path"])
    lines = git("ls-tree", "-r", "-l", "HEAD:crypto-notes").splitlines()
    blobs = [line.split(b"\t", 1)[0].split() for line in lines]
    if len(blobs) != manifest["selected_files"] or sum(int(row[3]) for row in blobs) != manifest["selected_blob_bytes"]:
        raise SystemExit("Curated snapshot size/count mismatch")
    print("Research snapshot pins match; curated files:", len(blobs))

if __name__ == "__main__":
    main()
