import Run.Rfc8554

namespace Run.Rfc9858
open Standards Standards.Rfc9858

def ops : List Op :=
  Rfc8554.family table1 table2 ++
  [("SHA-256/192", SHA256_192), ("SHAKE256/256", SHAKE256_256), ("SHAKE256/192", SHAKE256_192)].map fun (name, H) =>
    (name, fun | [.bytes M] => if h : _ then Rfc8554.one (H M h) else none | _ => none)

end Run.Rfc9858
