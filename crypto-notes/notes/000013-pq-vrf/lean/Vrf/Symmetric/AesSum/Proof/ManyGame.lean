import Vrf.Symmetric.AesSum.Proof.ManyTell
import Vrf.Symmetric.AesSum.Proof.Close
import Vrf.Symmetric.AesSum.Statement.Many
/-! # Many users: the games on fixed tables, and shapes among shifted edges -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Qrom
open scoped ENNReal
section
variable {Q Z Y Ω α B : Type} {R : Q → Type}
theorem fixed_each {g : (x : Q) → R x} {n} {f : Fin n → Prog Q R α} {v : Fin n → α} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ n ih =>
    show fixed g (f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons a w : Fin (n + 1) → α)) = _
    rw [Hop.fixed_bind, h, PMF.pure_bind, Hop.fixed_bind, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem calls_each {o : Q → Bool} {n a} {f : Fin n → Prog Q R α} (h : ∀ i, Law.Calls o (f i) a) : Law.Calls o (each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Hop.calls_le (h 0) (fun _ => calls_map (ih fun i => h i.succ) _) (by rw [Nat.succ_mul]; omega)
/-- The selection lemma (a), where each answer is read through a bijection that the point and the drawn tables fix. -/
theorem picks_shift [Fintype Y] [Nonempty Y] {t q d h : ℕ} (sel : Select.Tuples) (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (D : PMF B)
    {p : B → Prog (Q ⊕ Z) (Two R fun _ => Y) (List (Z × Y))} (hc : ∀ b, Counted all Sum.isRight 1 q d h (p b)) (σ : Ω → Z → Y ≃ Y)
    (ht : ∀ b ω g, ∀ l ∈ (fixed (both (tab ω) g) (p b)).support, ∀ e ∈ l, e.2 = σ ω e.1 (g e.1)) (S : (Fin t → Y) → Prop) {ρ : ℝ}
    (hρ : mean (unif (Fin t → Y)) (fun v => ind (S v)) ≤ .ofReal ρ) (t0 : 0 < t) :
    mean ((Core.beside (table τ tab) (.random fun _ => unif Y)).law (sample D >>= p)) (fun l => ind (Picks S l)) ≤
      .ofReal (work q d (h + 1) ^ t * ρ) := by
  cases isEmpty_or_nonempty Z with
  | inl _ => exact mean_le _ fun r _ => by rw [ind_neg fun ⟨j, _⟩ => isEmptyElim (j ⟨0, t0⟩).1]; exact zero_le
  | inr _ =>
  rw [mean_beside]
  refine mean_le _ fun (ω : Ω) _ => le_trans (le_of_eq ?_) <| sel B Z Q Y (List (Z × Y)) (fun _ => Y) R (fun _ => unif Y) D
    (fun _ => .fixed (tab ω)) all all t ⟨fun _ _ => True, fun _ z => σ ω z, fun _ => unif Y⟩ (fun _ => {v | S v})
    (fun b => (p b).via swap) (fun _ => Picks S) (fun l => if e : Picks S l then fun i => (e.choose i).1 else fun _ => Classical.arbitrary Z)
    q d h ρ (fun i z _ => ⟨rfl, fun y => ?_⟩) (fun w => ⟨?_, ?_, ?_⟩) (mean_le _ fun w _ => le_trans (le_of_eq ?_) hρ)
  · rw [mean_lawWith_sample_seq]
    refine mean_congr _ fun b _ => ?_
    rw [Select.passes, ← mean_ind_true, Env.law_map, mean_map]
    exact swap_law τ tab _ _ ω fun l => ind (Picks S l)
  · refine le_of_eq (congrArg (fun u : PMF Y => u y) (ext_mean fun φ => ?_))
    rw [mean_map]; exact (mean_unif_equiv (σ ω z) φ)
  · exact (Quantum.Lift.lift.1.1 _ _ _).1 _
  · have b := ((counting.2.1 _ _ _ _ all Sum.isRight).2 _ _ _ _ (hc w)).2.2.2 _ _ swap (Sum.elim all all) (Sum.elim all fun _ => false) 1
      (by rintro (x | z) <;> exact ⟨rfl, le_rfl, fun _ => trivial⟩)
    rw [one_mul, one_mul] at b; exact b
  · intro g _ l hl e
    rw [Env.law_fixed, Select.given, fixed_via (g' := fun x => match x with | .inl z => g z | .inr x => tab ω x)
      (by rintro (z | x) <;> rfl), fixed_via (g' := both (tab ω) g) (by rintro (x | z) <;> rfl)] at hl
    simp only [dif_pos e]
    obtain ⟨m, inj, s⟩ := e.choose_spec
    refine ⟨inj, fun _ => trivial, ?_⟩
    have : (fun i => σ ω (e.choose i).1 (g (e.choose i).1)) = fun i => (e.choose i).2 := funext fun i => (ht _ _ _ l hl _ (m i)).symm
    exact this ▸ s
  · refine tsum_congr fun y => congrArg (· * _) ?_
    simp [ENNReal.inv_pow]
variable {X : Type} [AddCommGroup X]
/-- Both ends of an edge, less c. -/
def shift (c : X) : X × X ≃ X × X := (Equiv.subRight c).prodCongr (Equiv.subRight c)
theorem chain_shift {c o u w : X} {l : List (X × X)} (h : Chain c (c + o) u l w) : Chain 0 o (u - c) (l.map (shift c)) (w - c) := by
  have near {u w : X} (h : Near c (c + o) u w) : Near 0 o (u - c) (w - c) := by
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Near]
  induction l generalizing u with
  | nil => exact near h
  | cons e l ih => exact h.imp (.imp near ih) (.imp near ih)
theorem cycle_shift {c o : X} {t} {e : Fin (t + 1) → X × X} (h : Cycle c (c + o) e) : Cycle 0 o fun i => shift c (e i) := by
  have := chain_shift h
  rwa [List.map_ofFn] at this
theorem tree_shift (c : X) {t} {e : Fin t → X × X} (h : Tree e) : Tree fun i => shift c (e i) :=
  let ⟨v, p, m, k⟩ := h; ⟨fun i => v i - c, p, m, fun i => (k i).imp (congrArg (shift c)) (congrArg (shift c))⟩
end

namespace Setting
variable {C : Setting} {G : (x : C.Call) → C.Ans x} {α : Type} {m : ℕ}
abbrev Crowd (C : Setting) (m : ℕ) := Prog (C.Call ⊕ (C.owned m).values.Ask) (Two C.Ans (C.owned m).values.Reply)
/-- The tables with m maps on blocks. -/
abbrev withAll (G : (x : C.Call) → C.Ans x) (f : Fin m → C.X → C.X) : (x : C.Call ⊕ Fin m × C.X) → C.Boxes m x :=
  both G fun x => f x.1 x.2
theorem fixed_tellers (A : (C.crowd m).Player Prop) (f : Fin m → C.X → C.X) :
    fixed (withAll G f) ((C.tellers m).run A ()) = (unif (Fin m → C.Seed)).bind fun s =>
      fixed (givesAll G (fun u => (s u, C.keyOf G (s u) (f u))) f) ((A fun u => (s u, C.keyOf G (s u) (f u))).via (strip G)) := by
  have hu (x) : fixed (withAll G f) (C.ups m x) = .pure (G x) := rfl
  have hb (u x) : fixed (withAll G f) (C.boxes m u x) = .pure (f u x) := rfl
  refine (fixed_code (C.tellers m) _ (fun s u => (s u, C.keyOf G (s u) (f u))) (fun s _ u => (s u, C.keyOf G (s u) (f u)))
    (fun s _ => givesAll G (fun u => (s u, C.keyOf G (s u) (f u))) f) (fun _ => Prod.fst) ?_ (fun _ _ _ => rfl) (fun s => ?_)
    (fun _ _ _ => rfl) A).trans (congrArg _ (funext fun s => run_blind _ _ _))
  · simp only [tellers, fixed_sample, Hop.fixed_bind, fun s : Fin m → C.Seed => fixed_each fun u => fixed_pair hu (hb u) (s u),
      PMF.pure_bind, Hop.fixed_pure]; rfl
  · rintro (x | a | p) l
    exacts [fixed_map_pure (fixed_value hu (hb _) _ _) _, a.elim, p.elim]
theorem fixed_crowd (A : (C.crowd m).Player Prop) : fixed G ((C.crowd m).bare.run A ()) =
    (unif (Fin m → C.K)).bind fun k => fixed (withAll G fun u => C.cipher G (k u)) ((C.tellers m).run A ()) := by
  have hu (x) : fixed G (call x) = .pure (G x) := rfl
  let pk (z : (Fin m → C.K) × (Fin m → C.Seed)) (u) := (z.2 u, C.keyOf G (z.2 u) (C.cipher G (z.1 u)))
  refine (fixed_code (C.crowd m).bare (unif _) pk (fun z _ => (pk z, z.1)) (fun z _ => givesAll G (pk z) fun u => C.cipher G (z.1 u))
    (fun _ => Prod.fst) ?_ (fun _ _ _ => rfl) (fun s => ?_) (fun _ _ _ => rfl) A).trans ?_
  · refine (Hop.fixed_map _ _ _).trans ?_
    simp only [fixed_sample, Hop.fixed_bind, fun (k : Fin m → C.K) (s : Fin m → C.Seed) =>
      fixed_each fun u => fixed_pair hu (C.fixed_aes G (k u)) (s u), PMF.pure_bind, Hop.fixed_pure, unif_prod]
    refine ext_mean fun φ => (mean_map _ _ _).trans ?_
    simp only [mean_map, mean_bind, mean_pure]; rfl
  · rintro (x | a | p) l
    exacts [fixed_map_pure (fixed_map_pure (fixed_value hu (C.fixed_aes G _) _ _) _) _, a.elim, p.elim]
  · simp only [run_blind, fixed_tellers, unif_prod, PMF.bind_bind, PMF.bind_map]; rfl
theorem fixed_sims (A : (C.crowd m).Player Prop) : fixed G (((C.sims m).game fun _ => unif C.X).run A ()) =
    (unif (Fin m → C.PK)).bind fun pk => (lawWith (memo (C := C.owned m)) ((A pk).via (strip G)) []).map Prod.fst :=
  congrArg (unif _).bind (funext fun pk => aside_memo (C := C.owned m) G ((C.sims m).game fun _ => unif C.X).ν (fun _ => rfl)
    ((C.sims m).game fun _ => unif C.X).host ((), []) (fun _ => rfl) (fun _ => rfl) (A pk))

/-- The ideal game, which at the end hashes the first n requested inputs and shifts each edge by its owner's block c. -/
def seekAll : (x : C.Call ⊕ (C.owned m).values.Ask) → (C.owned m).Seen →
    Prog C.Call C.Ans (Two C.Ans (C.owned m).values.Reply x × (C.owned m).Seen)
  | .inl z, l => (·, l) <$> call z
  | .inr c, l => sample (memo c l)
def shiftAll (pk : Fin m → C.PK) : (C.owned m).Seen → Prog C.Call C.Ans (List ((C.PK × C.In) × C.X × C.X))
  | [] => .ret []
  | r :: l => .ask (.inr (pk r.1.1, r.1.2)) fun e => left (C.base (pk r.1.1).1) >>= fun c =>
    (((pk r.1.1, r.1.2), shift c e) :: ·) <$> shiftAll pk l
def finderAll (n : ℕ) (pk : Fin m → C.PK) :
    Quantum.Code Unit (Two C.Ans (C.owned m).values.Reply) Prop Unit C.Ans (List ((C.PK × C.In) × C.X × C.X)) :=
  ⟨_, fun _ => pure ((), []), seekAll, fun _ l => shiftAll pk (l.take n)⟩
def shifted (G : (x : C.Call) → C.Ans x) (pk : Fin m → C.PK) (l : (C.owned m).Seen) : List ((C.PK × C.In) × C.X × C.X) :=
  l.map fun r => ((pk r.1.1, r.1.2), shift (C.root G (pk r.1.1).1) (C.edge G (pk r.1.1) r.1.2))
theorem fixed_finderAll (n) (pk : Fin m → C.PK) (p : C.Crowd m Prop) : fixed G ((finderAll n pk).run (fun _ => p) ()) =
    (lawWith memo (p.via (strip G)) []).map fun u => shifted G pk (u.2.take n) := by
  have all (l) : fixed G (shiftAll pk l) = .pure (shifted G pk l) := by
    induction l with
    | nil => rfl
    | cons r l ih => exact (Hop.fixed_bind ..).trans (by rw [fixed_root, PMF.pure_bind]; exact fixed_map_pure ih _)
  have one (l) : fixed G (p.serve seekAll l) = lawWith memo (p.via (strip G)) l := by
    induction p generalizing l with
    | ret a => rfl
    | draw d k ih => exact congrArg d.bind (funext fun b => ih b l)
    | ask c k ih =>
      cases c with
      | inl z => exact ih _ l
      | inr c => exact congrArg (memo c l).bind (funext fun r => ih r.1 r.2)
  show fixed G (p.serve seekAll [] >>= fun r => shiftAll pk (r.2.take n)) = _
  simp only [Hop.fixed_bind, one, all]; rfl
theorem finderAll_counted {q d h} (n) (pk : Fin m → C.PK) {p : C.Crowd m Prop} (hp : Counted (C.crowd m).mark C.hashes 1 q d h p) :
    Counted all Sum.isRight 1 q d (h + n) ((finderAll n pk).run (fun _ => p) ()) := by
  have : ∀ x, Nonempty (Two C.Ans (C.owned m).values.Reply x) := by
    rintro ((x | z) | x | a | p)
    exacts [⟨C.tab C.τ.support_nonempty.some x⟩, ⟨(0, 0)⟩, ⟨none⟩, a.elim, p.elim]
  have own (p : C.Crowd m Prop) (l) : Law.Own (C.crowd m).mark Sum.isRight seekAll p l 0 := by
    induction p generalizing l with
    | ret a => trivial
    | draw d k ih => exact fun b _ => ih b l
    | ask c k ih =>
      rcases c with z | x | a | p
      exacts [fun r => ih r l, fun r _ => ih r.1 r.2, a.elim, p.elim]
  have off {β : Type} (p : Prog C.Q C.R β) : Law.Calls Sum.isRight (left p : Prog C.Call C.Ans β) 0 := by
    induction p with
    | ret a => trivial
    | draw d k ih => exact fun b _ => ih b
    | ask x k ih => exact ⟨le_rfl, ih⟩
  have calls (l : (C.owned m).Seen) : Law.Calls Sum.isRight (shiftAll pk l) l.length := by
    induction l with
    | nil => trivial
    | cons r l ih => exact ⟨Nat.le_add_left _ _, fun _ => Hop.calls_le (off _) (fun _ => calls_map ih _) (by simp)⟩
  have := playing.2.1 _ _ _ _ _ _ _ _ (fun _ : Unit => p) (finderAll n pk) (C.crowd m).mark (C.hashes (S := C.crowd m)) all Sum.isRight 1 q d h 1 0 0 n
    ((playing.1 _ _ _ _ _ _ _ _ _ _).2.2.2.1 p hp) (by
      rintro ((x | z) | x | a | p) s m
      exacts [⟨call (R := C.Ans) (Sum.inl x), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩,
        ⟨call (R := C.Ans) (Sum.inr z), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, (nomatch m), a.elim, p.elim])
    (fun _ => own p []) fun _ l => calls_mono (calls _) (List.length_take_le _ _)
  simpa [add_comm] using ((playing.1 _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
def shapesAll (C : Setting) (t n : ℕ) (l : List ((C.PK × C.In) × C.X × C.X)) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, ind (Picks (Cycle (t := k) 0 C.one) l) + ind (Picks (Tree (t := t)) l)
theorem not_goodAll {t n : ℕ} {pk : Fin m → C.PK} {l} (nd : (l.map (·.1)).Nodup) (len : l.length ≤ n) (h : ¬ GoodAll G t n pk l) :
    1 ≤ C.shapesAll t n (shifted G pk l) + risks (t * (n + m)) (sumsAll G pk l) := by
  have pick {k} (u) {S S' : (Fin k → C.X × C.X) → Prop} (s : ∀ e, S e → S' fun i => shift (C.root G (pk u).1) (e i)) :
      Picks S (points G (pk u) (part u l)) → Picks S' (shifted G pk l) := fun ⟨j, hj, inj, e⟩ =>
    ⟨fun i => ((j i).1, shift (C.root G (pk u).1) (j i).2), fun i => by
      obtain ⟨r, hr, e⟩ := List.mem_map.1 (hj i)
      exact List.mem_map.2 ⟨_, mem_part.1 hr, congrArg (fun z => (z.1, shift _ z.2)) e⟩, inj, s _ e⟩
  have cases (u) := shape_cases (G := G) t (pk u) (nodup_part nd u) ((List.length_filterMap_le ..).trans len)
  by_cases c : ∀ u, Forest ((sumsAll G pk l u).map (·.1)) ∧ ∀ a, size ((sumsAll G pk l u).map (·.1)) a ≤ 2 * t
  · have p : ∑ u, pairs ((sumsAll G pk l u).map (·.1)) ≤ t * (n + m) :=
      (Finset.sum_le_sum fun u _ => pairs_le (c u).1 (c u).2).trans (by
        simp only [List.length_map, ← Finset.mul_sum, sum_sums]; gcongr)
    rw [risks, if_pos ⟨fun u => (c u).1, p⟩, if_pos (not_not.1 fun k => h ⟨len, fun u => ⟨(c u).1, (c u).2, fun x => k ⟨u, x⟩⟩⟩)]
    exact le_add_self
  obtain ⟨u, hu⟩ := not_forall.1 c
  rcases cases u with ⟨k, hk, e⟩ | e | e
  · exact ((ind_pos ⟨k, hk, pick u (fun _ => cycle_shift) e⟩).ge.trans (ind_exists_mem_le _ _)).trans (le_self_add.trans le_self_add)
  · exact (ind_pos (pick u (fun _ => tree_shift _) e)).ge.trans (le_add_self.trans le_self_add)
  · exact (hu e).elim
end Setting
end Vrf.Symmetric.AesSum
