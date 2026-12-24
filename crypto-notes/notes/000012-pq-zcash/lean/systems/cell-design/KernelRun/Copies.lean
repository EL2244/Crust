import KernelRun.Lookup
/-! Circuits that hold copies of the signature check. The kernel reads the rows around the copies, and the rows of the check itself stay a variable. -/
namespace KernelRun
open TowerField RowChecker Leaf Recursion Cell
/-- The rows i.g, and copies of the signature check Γ. A key is the place of a copy: its first fresh word, hash block and adder block, and the columns of its key and message. -/
structure Circuit where
  i : Input
  keys : List (List Nat)
  Γ : Gd
/-- The column of a copy that holds column c of the check, as in gadG. -/
def Circuit.column (a : Circuit) (key : List Nat) (c : Nat) : Nat := if c < 256 then (a.i.o :: key.drop 3).getD c 0
  else if c < 2 ^ 24 then 256 * ((if c % 256 < 188 then key.getD 1 0 else key.getD 2 0) + c / 256 - 1) + c % 256 else a.i.cols.getD (key.getD 0 0 + c - 2 ^ 24) 0
/-- An assignment meets the rows of the blocks, the rows i.g and, in each copy, the rows of the check. -/
def Circuit.Valid (a : Circuit) (w : Wv) : Prop := a.i.Valid w ∧ ∀ key ∈ a.keys, ∀ r ∈ a.Γ.rows, r.Holds fun c => w (a.column key c)
noncomputable abbrev Circuit.ctx (a : Circuit) : Ctx := a.i.narrow (rowsK a.i.g ++ a.keys.flatMap fun key => a.Γ.rows.map (ren (a.column key))).toArray
theorem Circuit.Valid.v {a : Circuit} {w} (h : a.Valid w) : @V a.ctx w := by
  refine ⟨h.1.1, fun b p q => .of (h.1.2.1 b p q).1, fun r m => ?_, h.1.2.1⟩
  rcases List.mem_append.1 (List.mem_toArray.1 m) with m | m
  · exact tableK_holds h.1.2.2 r (by rw [tableK_eq]; exact List.mem_toArray.2 m)
  · obtain ⟨key, k, m⟩ := List.mem_flatMap.1 m; obtain ⟨s, q, rfl⟩ := List.mem_map.1 m; exact (ren_holds ..).2 (h.2 key k s q)
/-- In the place of gadG: the copy must be one of those listed. -/
def Circuit.copy (a : Circuit) (ak msg : D Nat) : @G a.ctx (Nat → Nat) fun ρ w => a.Γ.Sat Full ((vrd ak).e w) ((vrd msg).e w) (fun c => w (ρ c)) := do
  let (i, nh, na) ← modifyGet fun s => ((s.i, s.nh, s.na), { s with i := s.i + a.Γ.nw, nh := s.nh + a.Γ.nh, na := s.na + a.Γ.na })
  let key := i :: nh :: na :: (ak.l ++ msg.l)
  if h : (a.i.zb ≤ nh ∧ nh + a.Γ.nh ≤ a.i.cap ∧ a.i.zb ≤ na ∧ na + a.Γ.na ≤ a.i.cap ∧ a.i.cap < 65535) ∧ key ∈ a.keys then
    pure ⟨a.column key, fun w hw => ⟨hw.1, by simp [Circuit.column, key, vrd, D.e, D.l, e_vr], by simp [Circuit.column, key, vrd, D.e, D.l, e_vr],
      fun k hk => ⟨_, hw.2.2.2 (nh + k) (by show a.i.zb ≤ _; omega) (by show _ < a.i.cap; omega), fun j hj => by
        simp only [Circuit.column, blk]; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; congr 1; show 256 * (nh + _ - 1) + _ = _; omega⟩,
      fun k hk => ⟨_, hw.2.2.2 (na + k) (by show a.i.zb ≤ _; omega) (by show _ < a.i.cap; omega), fun j hj hj' => by
        simp only [Circuit.column, blk]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; congr 1; show 256 * (na + _ - 1) + _ = _; omega⟩,
      fun r hr => (ren_holds ..).1 (hw.2.2.1 _ (List.mem_toArray.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨key, h.2, List.mem_map_of_mem hr⟩))))⟩⟩
  else throw s!"no copy at {key}"
end KernelRun
