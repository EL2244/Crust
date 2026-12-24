# Read by the scripts of this folder. It sets here, note, first (the ties of note 000001), work (a folder that goes at the end) and
# LEAN_PATH (by lake, after a build, unless it is set), and defines program.
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
note=$(cd "$here/../../.." && pwd)
first=$note/../000001-threshold-ml-dsa/lean/ties
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
ulimit -s unlimited
if [ -z "${LEAN_PATH:-}" ]; then
  (cd "$here/.." && lake build -q) >&2 
  LEAN_PATH=$(cd "$here/.." && lake env printenv LEAN_PATH)
fi
export LEAN_PATH LEAN_STACK_SIZE_KB=2000000
program() { # program TOP NAME [MODULE OLD NEW]: makes $work/NAME/run from test/TOP.lean, with one text of a module changed
  mkdir "$work/$2"
  FIRST=$here:$here/.. bash "$first/test/recompile/build.sh" "$1" "$work/$2" "${@:3}" > "$work/$2/log" 2>&1 || { tail "$work/$2/log"; return 1; }
}
