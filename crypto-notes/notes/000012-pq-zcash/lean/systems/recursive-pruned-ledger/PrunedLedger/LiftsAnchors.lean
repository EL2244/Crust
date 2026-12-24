import PrunedLedger.SupplyClaims
/-! Lifts and locality of anchors -/
namespace PrunedLedger.M
variable {T : Table} {H H' : Hash Nat} {ch : Chain}
theorem ancs_eq (ℓ) : ancs T H ch ℓ = (List.range ℓ).map (an T H ch) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [List.range_succ, List.map_append, ← ih]; rfl
theorem ancs_len (ℓ) : (ancs T H ch ℓ).length = ℓ := by simp [ancs_eq]
theorem ofEp_map (f : Nat → Nat) (ℓ e) :
    ofEp T ((List.range ℓ).map f) e = ((List.range ℓ).filter (ep T.P · = e)).map f := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    simp only [ofEp, List.range_succ, List.map_append, List.zipIdx_append, List.filter_append] at ih ⊢
    rw [ih]; by_cases h : ep T.P ℓ = e <;> simp [h]
theorem ep_cap (hT : T.Ok) (ℓ e) : ((List.range ℓ).filter (ep T.P · = e)).length ≤ 2 ^ (T.lg + 1) := by
  have L : T.P.L < T.P.E := (hT.at 0).L
  have := (List.subperm_of_subset (l₂ := List.range' (e * T.P.E) (2 * T.P.E)) (List.nodup_range.filter (ep T.P · = e))
    fun i (m : i ∈ (List.range ℓ).filter _) => by
      obtain rfl : ep T.P i = e := by simpa using (List.mem_filter.1 m).2
      have a := ep_mul_le (P := T.P) i
      have b : i + (T.P.E - T.P.L) ≤ (ep T.P i + 2) * T.P.E := heights (hT.at 0) i
      rw [List.mem_range'_1]; rw [Nat.add_mul] at b; omega).length_le
  rwa [List.length_range', hT.E, ← Nat.pow_succ'] at this
theorem lift_inj (hH : Inj H) {l : Lift} {ℓ} (len : l.π.length = T.lg + 2) (nz : l.lo ≠ 0)
    (e : l.hi H = an T H ch ℓ) : ∃ ℓ' < ℓ, ep T.P ℓ ≤ ep T.P ℓ' + 1 ∧ l.lo = an T H ch ℓ' := by
  have e := (an_open hH e.symm).2.2.2
  have hz : ∀ a, H .spn a ≠ 0 := fun _ => hH.ne
  obtain ⟨lo, _, _, _, π⟩ := l
  rcases List.eq_nil_or_concat π with rfl | ⟨π, ⟨b, y⟩, rfl⟩
  · cases len
  simp only [List.concat_eq_append] at *
  have len : T.lg + 1 = π.length := by simpa using len.symm
  unfold span at e; split at e
  · exact absurd e (climb_ne hz nz _)
  have t : ∀ f, climb (H .spn) lo π = tree (H .spn) (T.lg + 1) (ofEp T (ancs T H ch ℓ) f) →
      ∃ ℓ' < ℓ, ep T.P ℓ' = f ∧ lo = an T H ch ℓ' := fun f c => by
    have := List.mem_of_getElem? (tree_climb (fun _ _ e => (hH.eq.1 e).2) hz nz π _ (len ▸ c))
    rw [ancs_eq, ofEp_map] at this
    simpa [and_assoc, eq_comm] using this
  rw [climb_append] at e
  have e := (hH.eq.1 e).2
  cases b <;> simp only [side, spanArgs, ancs_len, if_true, Bool.false_eq_true, if_false, List.cons.injEq] at e
  · have e := e.1; split at e
    · exact absurd e (climb_ne hz nz _)
    · obtain ⟨i, a, b, c⟩ := t _ e; exact ⟨i, a, by omega, c⟩
  · obtain ⟨i, a, b, c⟩ := t _ e.2.1; exact ⟨i, a, by omega, c⟩
/-- the lift from an_i to an_ℓ -/
def liftTo (T : Table) (H : Hash Nat) (ch : Chain) (i ℓ : Nat) : Lift :=
  let as := ancs T H ch ℓ; let l := ofEp T as (ep T.P i); let up := ep T.P i = ep T.P ℓ
  ⟨an T H ch i, ep T.P ℓ, rt T.P H (ch.take ℓ), hist T.P H (ch.take ℓ),
    sibs (H .spn) (T.lg + 1) l (l.idxOf (an T H ch i)) ++ [(decide up, (spanArgs T H as).getD (if up then 0 else 1) 0)]⟩
theorem lift_exists (hT : T.Ok) {i ℓ} (lt : i < ℓ) (le : ep T.P ℓ ≤ ep T.P i + 1) : let l := liftTo T H ch i ℓ
    l.lo = an T H ch i ∧ l.π.length = T.lg + 2 ∧ l.hi H = an T H ch ℓ := by
  refine ⟨rfl, by simp [liftTo, sibs_len], ?_⟩
  have m : an T H ch i ∈ ofEp T (ancs T H ch ℓ) (ep T.P i) := by
    rw [ancs_eq, ofEp_map]; exact List.mem_map_of_mem (by simp [lt])
  have k := List.idxOf_lt_length_of_mem m
  have c : (ofEp T (ancs T H ch ℓ) (ep T.P i)).length ≤ 2 ^ (T.lg + 1) := by
    rw [ancs_eq, ofEp_map, List.length_map]; exact ep_cap hT ℓ _
  have s := (sibs_ok (h := H .spn) (T.lg + 1) _ _ (an T H ch i) (k.trans_le c)
    (by rw [List.getElem?_eq_getElem k]; simp)).1
  have mono : ep T.P i ≤ ep T.P ℓ := Nat.div_le_div_right (by omega)
  have ne : ancs T H ch ℓ ≠ [] := fun e => by have := ancs_len (T := T) (H := H) (ch := ch) ℓ; rw [e] at this; simp at this; omega
  simp only [liftTo, Lift.hi, climb_append, s, an.eq_1 T H ch ℓ, span, if_neg ne]
  by_cases u : ep T.P i = ep T.P ℓ
  · simp [climb, side, spanArgs, ancs_len, u]
  · simp [climb, side, spanArgs, ancs_len, u, show ep T.P ℓ ≠ 0 by omega, show ep T.P ℓ - 1 = ep T.P i by omega]
structure AnL (T : Table) (H H' : Hash Nat) (ch : Chain) (ℓ : Nat) : Prop where
  rt : rt T.P H' (ch.take ℓ) = rt T.P H (ch.take ℓ)
  hist : hist T.P H' (ch.take ℓ) = hist T.P H (ch.take ℓ)
  ancs : ancs T H' ch ℓ = ancs T H ch ℓ
  span : span T H' (M.ancs T H' ch ℓ) = span T H (M.ancs T H ch ℓ)
  an : an T H' ch ℓ = an T H ch ℓ
theorem tail_loc {P : Params} {c : Chain} (h : Agree H H' (anchorCalls P H c).tail) :
    PrunedLedger.AnL P H (fun t => if t = .an then H t else H' t) c := anchor_loc fun x m => by
  rcases List.mem_cons.1 m with rfl | m
  · rfl
  · split; exacts [rfl, h x m]
theorem an_loc (h : Agree H H' (anCalls T H ch)) : ∀ ℓ ≤ ch.length, AnL T H H' ch ℓ := by
  simp only [anCalls, ag_flat, List.mem_range, List.cons_append, ag_cons, ag_append] at h
  have k : ∀ ℓ ≤ ch.length, ancs T H' ch ℓ = ancs T H ch ℓ → AnL T H H' ch ℓ := fun ℓ l a => by
    obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := h ℓ (by omega)
    have t := tail_loc h2
    have r : rt T.P H' (ch.take ℓ) = rt T.P H (ch.take ℓ) := t.rt
    have s : hist T.P H' (ch.take ℓ) = hist T.P H (ch.take ℓ) := t.hist
    have p : span T H' (ancs T H' ch ℓ) = span T H (ancs T H ch ℓ) := by
      rw [a, span, span, ← h3]; simp only [spanArgs, ancs_len, tree_loc h4, tree_loc h5]
    exact ⟨r, s, a, p, by rw [an, r, s, p, h1, an]⟩
  intro ℓ; induction ℓ with
  | zero => exact fun l => k 0 l rfl
  | succ ℓ ih => exact fun l => k _ l (congrArg₂ (· ++ [·]) (ih (by omega)).ancs (ih (by omega)).an)
theorem Lift.loc {l : Lift} (h : Agree H H' (l.calls H)) : l.hi H' = l.hi H := by
  rw [Lift.hi, climb_loc (ag_cons.1 h).2]; exact (ag_cons.1 h).1
theorem lift_sound {l : Lift} {ℓ} (c : Clean H (l.calls H ++ anCalls T H ch)) (hl : ℓ ≤ ch.length)
    (len : l.π.length = T.lg + 2) (nz : l.lo ≠ 0) (e : l.hi H = an T H ch ℓ) : ∃ ℓ' < ℓ, l.lo = an T H ch ℓ' := by
  obtain ⟨G, i, g⟩ := transfer c
  have a := an_loc (ag_append.1 g).2
  obtain ⟨k, x, -, y⟩ := lift_inj (ch := ch) (ℓ := ℓ) i len nz (by rw [Lift.loc (ag_append.1 g).1, (a ℓ hl).an, e])
  exact ⟨k, x, (a k (by omega)).an ▸ y⟩
theorem read_inj (hT : T.Ok) (hH : Inj H) {ℓ q f} {r : Read} (hl : ℓ ≤ ch.length) (z : 0 ∉ F T.P ch f)
    (o : r.Ok T.P H q f (hist T.P H (ch.take ℓ))) : f < ep T.P ℓ ∧ q ∉ F T.P ch f := by
  obtain ⟨i, h1, h2, c⟩ := o
  have len : (ch.take ℓ).length = ℓ := by simp [hl]
  obtain ⟨a, b⟩ := climb_index hT hH .hn (hH.ne) c
  have hf : f < ep T.P ℓ := by simpa [files, len, i] using a
  simp only [i, files, len, List.getD, List.getElem?_map, List.getElem?_range hf, Option.map_some,
    Option.getD_some, file, List.mem_map, hH.eq, true_and, List.cons.injEq, and_true] at b
  obtain ⟨⟨lo, hi⟩, m, rfl, rfl⟩ := b
  rw [← F_final hT hf] at z ⊢
  exact ⟨hf, gap_absent z m h1 h2⟩
theorem AnchorClaims.loc {r : Read} {q f a} (h : Agree H H' (AnchorClaims.calls H r)) (o : r.Ok T.P H q f a) : r.Ok T.P H' q f a :=
  ⟨o.1, o.2.1, o.2.2.1, o.2.2.2.1, by rw [(ag_cons.1 h).1, climb_loc (ag_cons.1 h).2]; exact o.2.2.2.2⟩
theorem read_sound (hT : T.Ok) {ℓ q f} {r : Read} (c : Clean H (AnchorClaims.calls H r ++ anCalls T H ch)) (hl : ℓ ≤ ch.length)
    (z : 0 ∉ F T.P ch f) (o : r.Ok T.P H q f (hist T.P H (ch.take ℓ))) : f < ep T.P ℓ ∧ q ∉ F T.P ch f := by
  obtain ⟨G, i, g⟩ := transfer c
  exact read_inj hT i hl z ((an_loc (ag_append.1 g).2 ℓ hl).hist ▸ AnchorClaims.loc (ag_append.1 g).1 o)
end PrunedLedger.M
