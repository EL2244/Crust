import VrfRefine.Rotatable.Proof.Verify
/-! # The model's prover, in two parts -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Finset Vrf.Vole.Gadget Vrf.Vole.Shape Classical Polynomial
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g : (z : Z) → V z)
/-- The prover after its first message f, with slopes u and intercepts v. -/
def after (s : R.St) (m0 : R.M0) (say : List R.Ch → R.Msg) (δ : Bits S.Head) (sent : O.Sent) (σ : O.Salt) (top : O.T.Tops)
    (f : S.First) (u v : S.Tags) : Common.Prog Z V (Option (Proof O)) := do
  let h ← O.C.first s σ f m0
  let (M, c) ← O.C.one h
  let α := R.lines M u fun k => along (R.quad s m0 k) u.1 v.1 1
  let h ← O.C.second h α (R.lines M v fun k => along (R.quad s m0 k) u.1 v.1 2) (say [c])
  let (h, l) ← O.C.rounds R.more (fun _ => say) h [(c, say [c])]
  let χ ← O.C.chi h
  let A := Rel.coeffA (R.batch s m0 l χ) u v
  let h ← O.C.third h (fun k => A (k + 1)) (A 0)
  let some (i, c', o) ← O.search h (O.T.reveal σ top δ) (List.finRange _) | pure none
  pure (some ⟨sent, f.2.1, f.2.2, o, fun i => f.1 i (part c' i),
    m0, α, say [c], fun r => say ((l.map Prod.fst).drop (R.more - 1 - r)), fun k => A (k + 1), c', i⟩)
variable {O g}
theorem prove_of {s m0 w sent σ top spare seeds} {t : S.Tapes} {total : (i : Fin S.τ) → Bits S.Wit × (S.Mask → Idx (S.n i))}
    {y : S.Mask → S.K} {r} {z z' : S.E → Bits S.Mask} {u v} (h0 : val g O.nonce = sent) (h1 : val g (O.salt s sent) = σ)
    (h2 : val g (O.coins s σ w) = (top, spare)) (h3 : val g (O.T.grow σ top (w ∘ .inl)) = seeds)
    (h4 : ∀ i j, val g (O.leaf σ i j (seeds i j)) = t i j) (h5 : ∀ i, ∑ j, share seeds t i j = total i)
    (h6 : ∀ m, mask (fun p => (total p.1.1).2 m p.1.2) (spare m) = y m) (h7 : rows seeds t 0 = r)
    (h8 : ∀ e, val g (O.hash σ (fun i j => (t i j).1) e (label r e)) = z e)
    (h9 : ∀ e, val g (O.hash σ (fun i j => (t i j).1) e (label r e + S.cut w)) = z' e)
    (hu : (up w fun a => y (.inr a), fun m => y (.inl m)) = u) (hv : tags r z = v) :
    ∃ f : S.First, (∀ i j, f.1 i j = (t i j).1) ∧ (∀ i k, f.2.1.1 i k = w (.inr k) + (total i).1 (.inr k)) ∧
      (∀ e m, f.2.2 e m = z e m + z' e m + S.f e (y m)) ∧ ∀ tell,
      val g (O.prove (s, m0, tell) w) = val g (after O s m0 (tell fun a => y (.inr a)) (w ∘ .inl) sent σ top f u v) := by
  refine ⟨(fun i j => (t i j).1, (fun i k => w (.inr k) + (total i).1 (.inr k),
    fun m p => S.res (y m) p + (total p.1.1).2 m p.1.2), fun e m => z e m + z' e m + S.f e (y m)),
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun tell => ?_⟩
  obtain rfl := funext₂ h4; obtain rfl := funext h5; obtain rfl := funext h6; subst h7 hu hv
  obtain rfl := funext h8; obtain rfl := funext h9
  simp only [Ops.prove, after, val_bind, h0, h1, h2, h3, val_allD, val_all]
  rfl
/-- What a counter gives. -/
def tried (O : Ops R Z V) (g : (z : Z) → V z) (h : O.C.D) (reveal : S.Chal → Common.Prog Z V (Option O.T.Open)) (i : Fin O.C.counters) :=
  (val g (O.C.last h i)).bind fun c => if c = 0 then none else (val g (reveal c)).map fun o => (i, c, o)
theorem search_val (h reveal l) : val g (O.search h reveal l) = l.findSome? (tried O g h reveal) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Ops.search, val_bind, List.findSome?_cons, tried]
    cases val g (O.C.last h i) with
    | none => exact ih
    | some c =>
      by_cases d : c = 0
      · simp only [d, if_true, Option.bind_some]; exact ih
      · simp only [d, if_false, Option.bind_some, val_bind]
        cases val g (reveal c) with
        | none => exact ih
        | some o => rfl
theorem after_of {s m0 say δ sent σ top f u v a M c α β m1 b d l ms χ A e} (h1 : val g (O.C.first s σ f m0) = a)
    (h2 : val g (O.C.one a) = (M, c)) (hα : R.lines M u (fun k => along (R.quad s m0 k) u.1 v.1 1) = α)
    (hβ : R.lines M v (fun k => along (R.quad s m0 k) u.1 v.1 2) = β) (hm : say [c] = m1) (h3 : val g (O.C.second a α β m1) = b)
    (h4 : val g (O.C.rounds R.more (fun _ => say) b [(c, m1)]) = (d, l))
    (hs : (fun r : Fin R.more => say ((l.map Prod.fst).drop (R.more - 1 - r))) = ms) (h5 : val g (O.C.chi d) = χ)
    (hA : Rel.coeffA (R.batch s m0 l χ) u v = A) (h6 : val g (O.C.third d (fun k => A (k + 1)) (A 0)) = e) :
    val g (after O s m0 say δ sent σ top f u v) = ((List.finRange _).findSome? (tried O g e (O.T.reveal σ top δ))).map fun y =>
      ⟨sent, f.2.1, f.2.2, y.2.2, fun i => f.1 i (part y.2.1 i), m0, α, m1, ms, fun k => A (k + 1), y.2.1, y.1⟩ := by
  simp only [after, val_bind, h1, h2, hα, hβ, hm, h3, h4, hs, h5, hA, h6, search_val]
  cases List.findSome? _ _ <;> rfl
end
theorem findSome_first {n : ℕ} {β : Type} (f : Fin n → Option β) (i : Fin n) (h : ∀ j < i, f j = none) (b) (e : f i = some b) :
    (List.finRange n).findSome? f = some b := by
  refine List.findSome?_eq_some_iff.2 ⟨(List.finRange n).take i, i, (List.finRange n).drop (i + 1), ?_, e, fun j m => h j ?_⟩
  · conv_lhs => rw [← List.take_append_drop i (List.finRange n), List.drop_eq_getElem_cons (by simp)]
    simp
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 m
    simp only [List.length_take] at hk
    simp [Fin.lt_def]; omega
theorem along_eq {K ι : Type} [Field K] [Fintype K] (hK : 10 ≤ Fintype.card K) {φ : (ι → K) → K} {u v} (c : ℕ → K)
    (h : ∀ t : K, φ (u + t • v) = ∑ i ∈ range 10, c i * t ^ i) {k} (hk : k < 10) :
    along φ u v k = c k := by
  have d : (∑ i ∈ range 10, monomial i (c i) : K[X]).degree < #(univ : Finset K) := by
    refine (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i m => (degree_monomial_le ..).trans_lt ?_)
    rw [card_univ]; exact_mod_cast (mem_range.1 m).trans_le hK
  have := Lagrange.eq_interpolate (s := univ) (v := id) (fun _ _ _ _ e => e) d
  rw [along, show (fun t => φ (u + t • v)) = fun t => (∑ i ∈ range 10, monomial i (c i) : K[X]).eval (id t) from
    funext fun t => by simp [h, eval_finsetSum], ← this]
  simp [coeff_monomial, hk]
theorem spec_all {ι α : Type} [Zero ι] {m : Result α} {P : ι → α → Prop} (h : ∀ t, m ⦃ P t ⦄) : m ⦃ r => ∀ t, P t r ⦄ := by
  obtain ⟨y, e, -⟩ := WP.spec_imp_exists (h 0)
  exact WP.exists_imp_spec ⟨y, e, fun t => by simpa [e] using h t⟩

variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
theorem talk_drop (h m j k) : (talk g z h m (j + k)).2.drop k = (talk g z h m j).2 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih
theorem size_le (s : z.Step) : s.size ≤ 2 := by cases s <;> simp [Size.Step.size]
theorem sent_msgAt (l : List K) (hl : l.length = pads z) :
    (List.range (z.steps.length + 1)).flatMap (fun t => sent z t (msgAt z l t)) = l.map Gf.word := by
  have : ∀ k ≤ z.steps.length, (List.range k).flatMap (fun t => sent z t (msgAt z l t)) =
      (l.take ((z.steps.take k).map (·.size)).sum).map Gf.word := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih (by omega), List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append,
        List.take_add, List.map_append, List.flatMap_singleton, sent, List.getElem?_eq_getElem hk]
      congr 2
      have p : ∀ i (h : i < z.steps[k].size), padNo ⟨z.steps[k], i, h⟩ = ((z.steps.take k).map (·.size)).sum + i := fun i h => by
        simp [padNo, (nodup_steps z).idxOf_getElem]
      have := size_le z.steps[k]
      have q : ((z.steps.take k).map (·.size)).sum + z.steps[k].size ≤ l.length := by
        rcases Nat.eq_zero_or_pos z.steps[k].size with e | e
        · rw [e, hl, pads]; exact ((List.take_sublist ..).map _).sum_le_sum (by simp)
        · have := (fills_pad z).lt ⟨z.steps[k], z.steps[k].size - 1, by omega⟩
          rw [p] at this; omega
      generalize ((z.steps.take k).map (·.size)).sum = o at p q ⊢
      refine List.ext_getElem (by simp; omega) fun i a _ => ?_
      have a : i < z.steps[k].size := by simp at a; omega
      simp only [List.getElem_take, List.getElem_ofFn, msgAt, List.getElem?_eq_getElem hk, Option.elim, dif_pos a, p, List.getElem_drop]
      exact List.getD_eq_getElem ..
  rw [List.range_succ, List.flatMap_append, this _ le_rfl, List.take_length, ← pads, ← hl, List.take_length]
  simp [sent]
theorem zip_flat {α β : Type} (n : ℕ) (m : ℕ → α) (f : ℕ → α → List β) :
    ((m 0 :: List.ofFn fun r : Fin n => m (r + 1)).zipIdx.flatMap fun y => f y.2 y.1) = (List.range (n + 1)).flatMap fun t => f t (m t) := by
  have : (m 0 :: List.ofFn fun r : Fin n => m (r + 1)).zipIdx = (List.range (n + 1)).map fun t => (m t, t) :=
    List.ext_getElem (by simp) fun i _ _ => by cases i <;> simp [add_comm]
  rw [this, List.flatMap_map]
omit [Fintype W] in
/-- A proof whose fields are the lists that are joined. -/
theorem spells_join (F : Form cap L) (p : vole.proof.Proof) (e : p.shape.witness_bits.val = F.ℓ ∧ p.shape.pads.val = pads z)
    (h0 : p.corrections.val.length = 11 ∧ ∀ s ∈ p.corrections.val, Whole F.ℓ s.val)
    (h1 : p.garbled.val.length = 312 ∧ ∀ s ∈ p.garbled.val, Whole (masks z) s.val) (h2 : p.line_slopes.val.length = 4)
    (h3 : p.messages.val.length = pads z) (h4 : p.coefficients.val.length = 8) (l : List ℕ) (hl : l.length ≤ 106)
    (hl' : ∀ y ∈ l, y < 2 ^ 128) (h5 : nats p.seeds.val = (List.range 106).map (l.getD · 0)) (h6 : p.hidden_commitments.val.length = 11) :
    Spells F p ((F.layout.zip [p.corrections.val.map (num ·.val), p.garbled.val.map (num ·.val), nats p.line_slopes.val,
      nats p.messages.val, nats p.coefficients.val, l, p.hidden_commitments.val.map dig, [p.challenge.val, p.salt.val],
      [p.counter.val]]).foldr (fun y rest => Nat.ofDigits (2 ^ y.1.1) y.2 + 2 ^ (y.1.1 * y.1.2) * rest) 0) := by
  generalize hf : (_ :: _ : List (List ℕ)) = f
  have fit : ∀ n < 9, f[n]!.length ≤ F.layout[n]!.2 ∧ ∀ y ∈ f[n]!, y < 2 ^ F.layout[n]!.1 := by
    subst hf
    intro n hn
    have d : ∀ a : Array U8 32#usize, dig a < 2 ^ 256 := fun a => by simpa [dig] using number_lt (bytes a.val)
    have := p.challenge.hBounds; have := p.salt.hBounds; have := p.counter.hBounds
    interval_cases n <;> simp only [Form.layout, List.getElem!_cons_succ, List.getElem!_cons_zero, List.length_map, Rust.nats_length,
      List.forall_mem_map]
    exacts [⟨h0.1.le, fun s m => (h0.2 s m).2⟩, ⟨h1.1.le, fun s m => (h1.2 s m).2⟩, ⟨h2.le, nats_lt _⟩, ⟨h3.le, nats_lt _⟩,
      ⟨h4.le, nats_lt _⟩, ⟨hl, hl'⟩, ⟨h6.le, fun a _ => d a⟩, ⟨le_rfl, by simp_all⟩, ⟨le_rfl, by simp_all⟩]
  have it := item_join F f (by rw [← hf]; rfl) fit
  have all : ∀ n < 9, ∀ k, f[n]!.length = k → k = F.layout[n]!.2 → f[n]! = (List.range k).map (F.item _ n) := fun n hn k a b =>
    List.ext_getElem (by rw [a, List.length_map, List.length_range]) fun i c _ => by
      rw [List.getElem_map, List.getElem_range, it n i hn (by omega), List.getD_eq_getElem _ _ c]
  generalize List.foldr _ _ _ = x at it all ⊢
  subst hf
  exact ⟨e, ⟨all 0 (by omega) 11 ((List.length_map _).trans h0.1) rfl, fun s m => (h0.2 s m).1⟩,
    ⟨all 1 (by omega) 312 ((List.length_map _).trans h1.1) rfl, fun s m => (h1.2 s m).1⟩,
    all 2 (by omega) 4 ((List.length_map _).trans h2) rfl, all 3 (by omega) _ ((List.length_map _).trans h3) rfl,
    all 4 (by omega) 8 ((List.length_map _).trans h4) rfl,
    h5.trans (List.map_congr_left fun i m => (it 5 i (by omega) (List.mem_range.1 m)).symm),
    all 6 (by omega) 11 ((List.length_map _).trans h6) rfl,
    (it 7 0 (by omega) two_pos).symm, (it 7 1 (by omega) one_lt_two).symm, (it 8 0 (by omega) one_pos).symm⟩
end VrfRefine.Rotatable
