#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lean --version
lake --version
lake build
python3 -I -B scripts/audit.py

lake env lean --run Main.lean examples
