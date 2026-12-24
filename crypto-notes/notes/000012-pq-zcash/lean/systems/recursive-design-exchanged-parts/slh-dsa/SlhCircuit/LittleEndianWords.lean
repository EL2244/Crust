import SlhCircuit.SlhVerifyEnd
namespace SlhRows
open TowerField
/-- the bytes of little-endian words -/
def un (l : List K) : B := l.flatMap fun k => leB (b64 k)
theorem by_ix {f : {α : Type} → List α → List α} (n) (m : ∀ (g : Nat → Bool) l, f (l.map g) = (f l).map g) (e : f (List.range n) = List.range n) (l : B) (h : l.length = n) : f l = l := by
  have : l = (List.range n).map (l.getD · false) := List.ext_getElem (by simp [h]) fun i a b => by simp [List.getD_eq_getElem?_getD, a]
  rw [this, m, e]
theorem leB_map {α β} (g : α → β) (l) : leB (l.map g) = (leB l).map g := by simp [leB, List.map_flatten, Function.comp_def, List.map_take, List.map_drop]
theorem un_le (x : B) (h : x.length = 512) : un ((List.range 8).map (leW x)) = x := by
  rw [un, List.flatMap_map, List.flatMap_congr (g := fun i => (x.drop (64 * i)).take 64) fun i m => ?_]
  · exact by_ix (f := fun x => (List.range 8).flatMap fun i => (x.drop (64 * i)).take 64) 512 (fun g l => by simp [List.map_flatMap, List.map_take, List.map_drop]) (by decide +kernel) x h
  · have l : ((x.drop (64 * i)).take 64).length = 64 := by have := List.mem_range.1 m; simp; omega
    rw [leW]; generalize (x.drop _).take 64 = y at *
    rw [b64_toN (by simp [leB, List.range_succ, l])]
    exact by_ix (f := fun x => leB (leB x)) 64 (fun g l => by simp only [leB_map]) (by decide +kernel) y l
theorem Concl.words {E ctx c0 c1 c2 c3 w o} (h : Concl E ctx [c0, c1, c2, c3] w o) : let z := fun j => w (256 * E.blk + j)
    (z 166 = 0#64 ∧ z 167 = 0x100000a00000040 ∧ z 176 = c0 ∧ z 177 = c1 ∧ z 178 = c2 ∧ z 179 = c3) ∧ verify (un [z 172, z 173, z 174, z 175]) (o.sig w) ctx (un [z 168, z 169, z 170, z 171]) = true := by
  obtain ⟨v, l, r⟩ := h
  have p : (vb w o.pk).length = 256 := by simp only [verify_eq_fast, Fast.verify, Fast.rawVerify, Bool.and_eq_true, beq_iff_eq] at v; exact v.2.1.1.2
  have u := un_le (vb w o.pk ++ vb w o.y) (by rw [List.length_append, p, l])
  have g : ∀ f : Nat → K, (List.range 8).map f = [f 0, f 1, f 2, f 3] ++ [f 4, f 5, f 6, f 7] := fun _ => rfl
  have g2 : ∀ f : Nat → K, (List.range 14).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13] := fun _ => rfl
  rw [g, g2] at r; simp only [List.cons_append, List.nil_append, List.cons.injEq, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at r
  rw [g, un, List.flatMap_append] at u
  obtain ⟨a, b⟩ := List.append_inj u (by simp [p, leB, List.range_succ])
  simp only [r, un, a, b, v, and_self]
end SlhRows
