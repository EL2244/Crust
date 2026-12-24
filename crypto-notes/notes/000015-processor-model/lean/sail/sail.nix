# Sail, from the source that models.sh fetches, with the solver that its type checker calls.
{ sail, nixpkgs ? builtins.fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/c59305bab2065cfecc4944690d9eedbb56f3a9fa.tar.gz";
    sha256 = "sha256-69xHQhAeMAD2wDXO7T2pcOZIF9Sga2W+JkmY2a11Ops="; } }:
let pkgs = import nixpkgs { config = { }; overlays = [ ]; };
in pkgs.ocamlPackages.sail.overrideAttrs (old: {
  version = "pinned";
  src = builtins.path { name = "sail"; path = /. + sail; filter = p: _: baseNameOf p != ".git"; };
  patches = [ ];
  preBuild = "rm -rf aarch64 aarch64_small arm old test";
  postInstall = "wrapProgram $out/bin/sail --set SAIL_DIR $out/share/sail --prefix PATH : ${pkgs.z3}/bin";
})
