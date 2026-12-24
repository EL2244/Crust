import Vrf.Vole.Statement.Fresh
import Vrf.Vole.Padded.Main
import Vrf.Vole.Proof.Hide.Defs
/-! # A fresh string is not guessed -/
noncomputable section
namespace Vrf.Vole
open Classical Common Nizk Prog
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (F : Faker O)
  {St W K G α : Type} {RG : G → Type} (U : Outer R St W K) (once : Prop) (t : ℕ)
namespace Fresh
open Padded
local notation "Γ" => O.system F U once t
local notation "Γ₀" => O.system F (Outer.hiding (Outer.numbered R)) once t
def number {β : Type} : List β → List (ℕ × β) | [] => [] | x :: l => (l.length, x) :: number l
theorem number_lt {β : Type} : ∀ {l : List β} {x}, x ∈ number l → x.1 < l.length
  | _ :: l, x, h => (List.mem_cons.1 h).elim (fun e => by simp [e]) fun h => (number_lt h).trans (by simp)
theorem number_map {β γ : Type} (f : β → γ) : ∀ l : List β, number (l.map f) = (number l).map (Prod.map id f)
  | [] => rfl
  | _ :: l => by simp [number, number_map f l]
theorem number_snd {β : Type} : ∀ l : List β, (number l).map Prod.snd = l
  | [] => rfl
  | _ :: l => by simp [number, number_snd l]
theorem number_eq {β : Type} : ∀ {l : List β} {x y}, x ∈ number l → y ∈ number l → x.1 = y.1 → x = y
  | _ :: l, x, y, hx, hy, e => by
    rcases List.mem_cons.1 hx with a | a <;> rcases List.mem_cons.1 hy with b | b
    · rw [a, b]
    · have := number_lt b; rw [← e, a] at this; simp at this
    · have := number_lt a; rw [e, b] at this; simp at this
    · exact number_eq a b e
def key (x : ℕ × Entry O F U) : ℕ × R.St × R.Say := (x.1, U.st x.2.1.1.1.1, x.2.1.1.2.2)
def inner (n : Mem O F U) : ℕ × List ((ℕ × R.St × R.Say) × Bits S.Wit) × (Γ₀).State :=
  (n.1.length, (number n.1).map fun x => (key O F U x, x.2.1.1.2.1),
    ⟨(number n.1).map fun x => (key O F U x, x.2.2), (number n.1).map (key O F U), n.2.1, n.2.2, False, False⟩)
variable {once t} (ho : ¬ once) (hh : U.Honest) (hc : U.Offset)
include ho hh hc
theorem admits {s w y} (h : U.rel s w) (hy : y ∈ (U.wit s w).support) (k L) : (Γ₀).Admits L (k, U.st s, y.2) y.1 :=
  ⟨⟨hh s w h y hy, fun y' e => by
    obtain rfl : y' = (y.1, y.2) := (PMF.mem_support_pure_iff _ _).1 e
    exact hc s w h y hy⟩, fun o => (ho o).elim⟩
theorem inner_same (B : Asker RG V St W (Proof O) α) :
    ((fun r => ((r.1, (inner O F U once t r.2).2.1), (inner O F U once t r.2).2.2)) <$> B.serve (host O F U) ([], [], [])).Same
      ((Γ₀).ideal true ((Γ₀).forget (U.numbering B))) := by
  rw [System.ideal, System.forget, serve_serve_pair, Outer.numbering, serve_map, serve_serve_pair]
  refine (Same.of_eq ?_).trans (((((serve_abs_same (inner O F U once t) (h := host (RG := RG) O F U) (fun c n => ?_) B
    ([], [], [])).map _).map _).map _))
  · simp only [Functor.map_map]
  cases c with
  | other g => exact .refl _
  | hash z =>
    refine .of_eq ?_
    have : (Γ₀).set (inner O F U once t n).2.2.sim z = n.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z := by
      conv_rhs => rw [← number_snd n.1, List.findSome?_map]
      exact List.findSome?_map
    simp only [host, Outer.numberHost, System.forgetHost, serve_map, serve_call, System.idealHost, System.query, this]
    cases n.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z <;> rfl
  | prove s w =>
    simp only [host, Outer.numberHost]
    by_cases h : U.rel s w
    swap
    · rw [dif_neg h, if_neg h]; exact .refl _
    rw [dif_pos h, if_pos h, _root_.map_bind, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
    refine Same.sample_right _ fun y hy => ?_
    simp only [dif_pos hy, serve_call, System.forgetHost, if_pos (admits O F U ho hh hc h hy _ _), serve_map,
      map_simulate O F ho, Functor.map_map]
    refine (Same.of_eq ?_).trans ((Same.sample_pure y.2 _).symm.map _)
    rw [Functor.map_map]; rfl
theorem real_same (B : Asker RG V St W (Proof O) α) : ((Γ).real B).Same ((Γ₀).real (U.numbering B)) := by
  have key (k L L') : (Prod.fst <$> B.serve (Γ).realHost L).Same ((·.1.1) <$> (B.serve U.numberHost k).serve
        (Γ₀).realHost L') := by
    induction B using Prog.induction_do generalizing k L L' with
    | hp a => exact .refl _
    | hs β l f ih => exact Same.right (sample l) fun b => ih b k L L'
    | hc c f ih =>
      simp only [serve_seq, serve_call, _root_.map_bind]
      cases c with
      | other g => exact Same.call_right _ fun r => ih r k L L'
      | hash z => exact Same.call_right _ fun r => ih r k L L'
      | prove s w =>
        have : (Γ).Admits L s w ↔ U.rel s w := ⟨And.left, fun h => ⟨h, fun o => (ho o).elim⟩⟩
        simp only [System.realHost, this, Outer.numberHost]
        split_ifs with h
        · have pe : (Γ).prove s w = sample (U.wit s w) >>= fun y => O.prove (U.st s, y.2) y.1 := rfl
          simp only [pe, own_bind, own_sample, serve_seq, serve_sample, _root_.map_bind, LawfulMonad.bind_assoc, bind_map_left]
          refine Same.sample_right _ fun y hy => ?_
          simp only [serve_map, serve_call, System.realHost, bind_map_left]
          rw [if_pos (admits O F U (t := t) ho hh hc h hy k L'), bind_map_left]
          refine .trans (.right _ fun r => ih r (k + 1) _ (((k, U.st s, y.2), y.1) :: L')) (.left ?_ _)
          exact ((Same.sample_pure (y.1, y.2) fun a => O.prove (U.st s, a.2) a.1).via _).symm
        · exact ih none k L L'
  rw [System.real, System.real, Outer.numbering, serve_map, Functor.map_map]
  exact key 0 [] []
omit ho hh hc

/-! ## The guesses -/
abbrev Vis := List (Option (O.Made F)) × Log V × Log V
def vis (n : Mem O F U) : Vis O F := (n.1.map (·.2), n.2)
/-- The simulated world without the strings. -/
def blindHost : (c : Ask G Z St W) → Vis O F → World RG V (c.Reply RG V (Proof O) × Vis O F)
  | .other g, n => (·, n) <$> call (Sum.inl g)
  | .hash z, n => own (match n.1.findSome? fun y => y.bind fun m => F.install m.plan m.h z with
    | some v => pure (v, n.1, ⟨z, v⟩ :: n.2.1, n.2.2)
    | none => (fun v => (v, n.1, ⟨z, v⟩ :: n.2.1, ⟨z, v⟩ :: n.2.2)) <$> call z)
  | .prove s w, n => if U.rel s w then sample (U.wit s w) >>= fun y =>
      (fun r => (r.1.map (·.π), r.1 :: n.1, n.2.1, r.2)) <$> own (record (O.fake F (U.st s, y.2)) n.2.2) else pure (none, n)
variable (t)
/-- All guesses, each with the number of its request. -/
def tries (v : Vis O F) : List (ℕ × Bits S.Label) := v.2.1.flatMap fun z =>
  ((number v.1).flatMap fun y => y.2.elim [] fun m => (F.guess m.σ m.π m.note z).map (y.1, ·)).take t
def score (κ : ℕ × Bits S.Label → ℝ≥0∞) (v : Vis O F) : ℝ≥0∞ := ((tries O F t v).map κ).sum
def right (l : List (Entry O F U)) (c : ℕ × Bits S.Label) : Prop := ∃ e ∈ number l, e.1 = c.1 ∧ S.cut e.2.1.1.2.1 = c.2
def weight (η : ℝ≥0∞) (l : List (Entry O F U)) (c : ℕ × Bits S.Label) : ℝ≥0∞ := if c.1 < l.length then ind (right O F U l c) else η
theorem spread_list {A B C : Type} (μ : PMF (A × B)) (ν : B → PMF (List C)) (κ : A × B → C → ℝ≥0∞) (κ₀ : C → ℝ≥0∞)
    (h : ∀ b c, mean μ (fun y => ind (y.2 = b) * κ y c) ≤ κ₀ c * mean μ fun y => ind (y.2 = b)) :
    mean μ (fun y => mean (ν y.2) fun l => (l.map (κ y)).sum) ≤ mean μ fun y => mean (ν y.2) fun l => (l.map κ₀).sum := by
  rw [mean_split μ Prod.snd fun b y => mean (ν b) fun l => (l.map (κ y)).sum,
    mean_split μ Prod.snd fun b _ => mean (ν b) fun l => (l.map κ₀).sum]
  refine ENNReal.tsum_le_tsum fun b => ?_
  simp only [← mean_mul]
  rw [mean_comm, mean_comm μ]
  refine mean_mono _ fun l hl => ?_
  clear hl
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, mean_add]
    exact add_le_add ((h b c).trans (by rw [mean_mul_const, mul_comm])) ih
theorem scores {η : ℝ} (hs : U.Spread η) {τ : Type} (H : (c : G ⊕ Z) → τ → PMF (Two RG V c × τ)) (B : Asker RG V St W (Proof O) α)
    (n : Mem O F U) (u : τ) :
    mean (lawWith H (B.serve (host O F U) n) u) (fun r => score O F t (ind ∘ right O F U r.1.2.1) (vis O F U r.1.2)) ≤
      mean (lawWith H (B.serve (blindHost O F U) (vis O F U n)) u) fun r => score O F t (weight O F U (.ofReal η) n.1) r.1.2 := by
  induction B using Prog.induction_do generalizing n u with
  | hp a =>
    simp only [serve_pure, mean_lawWith_pure]
    refine List.sum_le_sum fun c _ => ?_
    unfold weight; split
    · rfl
    · next h => exact (ind_neg fun ⟨e, he, a, _⟩ => h (a ▸ number_lt he)).trans_le zero_le
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
    exact mean_mono _ fun b _ => ih b n u
  | hc c f ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    cases c with
    | other g => simp only [host, blindHost, mean_lawWith_map]; exact mean_mono _ fun r _ => ih _ n _
    | hash z =>
      have : (vis O F U n).1.findSome? (fun y => y.bind fun m => F.install m.plan m.h z) =
          n.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z := List.findSome?_map
      simp only [host, blindHost, this]
      cases n.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z
      · simp only [own_map, mean_lawWith_map]; exact mean_mono _ fun r _ => ih _ (n.1, _, _) _
      · simp only [own_pure, mean_lawWith_pure]; exact ih _ (n.1, _, _) _
    | prove s w =>
      simp only [host, blindHost]
      by_cases h : U.rel s w
      swap
      · simp only [dif_neg h, if_neg h, mean_lawWith_pure]; exact ih _ n _
      simp only [dif_pos h, if_pos h, mean_lawWith_sample_seq]
      let ν (a : R.Say) := (lawWith H (own (record (O.fake F (U.st s, a)) n.2.2)) u).bind fun r =>
        (lawWith H ((f (r.1.1.map (·.π))).serve (blindHost O F U) (r.1.1 :: (vis O F U n).1, n.2.1, r.1.2)) r.2).map
          fun r => tries O F t r.1.2
      let κ (y : Bits S.Wit × R.Say) (c : ℕ × Bits S.Label) :=
        if c.1 = n.1.length then ind (S.cut y.1 = c.2) else weight O F U (.ofReal η) n.1 c
      refine le_trans (mean_mono _ fun y hy => ?_) ((spread_list (U.wit s w) ν κ (weight O F U (.ofReal η) n.1) fun b c => ?_).trans
        (le_of_eq ?_))
      · simp only [dif_pos hy, mean_lawWith_map, ν, mean_bind, mean_map]
        refine mean_mono _ fun r _ => (ih _ _ _).trans (mean_mono _ fun r' _ => List.sum_le_sum fun c _ => ?_)
        simp only [weight, κ, List.length_cons]
        rcases lt_trichotomy c.1 n.1.length with a | a | a
        · rw [if_pos (by omega), if_neg a.ne, if_pos a]
          exact ind_mono fun ⟨e, he, b⟩ => ⟨e, (List.mem_cons.1 he).resolve_left fun x => by rw [x] at b; omega, b⟩
        · rw [if_pos (by omega), if_pos a]
          refine ind_mono fun ⟨e, he, b⟩ => ?_
          rcases List.mem_cons.1 he with x | x
          · rw [x] at b; exact b.2
          · have := number_lt x; omega
        · rw [if_neg (by omega), if_neg a.ne', if_neg (by omega)]
      · simp only [κ]
        split
        · next a =>
          rw [weight, if_neg (by omega), mean_ind]
          simp only [← ind_and, mean_ind]
          exact hs s w h b c.2
        · rw [mean_mul_const, mul_comm]
      · simp only [mean_lawWith_map, ν, mean_bind, mean_map]; rfl
theorem asked_le {τ : Type} (H : (c : G ⊕ Z) → τ → PMF (Two RG V c × τ)) {B : Asker RG V St W (Proof O) α} {q m}
    (hB : B.Fits q m) (n : Vis O F) (u : τ) :
    ∀ r ∈ (lawWith H (B.serve (blindHost O F U) n) u).support, r.1.2.2.1.length ≤ n.2.1.length + q := by
  have h := hB.1
  clear hB
  induction B generalizing q n u with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact Nat.le_add_right ..
  | draw l f ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b n u (h b hb) r hr
  | ask c f ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    have := ih _ _ _ (h.2 _) r hr
    have l : Leaves (fun x => x.2.2.1.length = n.2.1.length + (c matches .hash _).toNat) (blindHost (RG := RG) O F U c n) := by
      cases c with
      | other g => exact fun _ => rfl
      | hash z =>
        refine leaves_own ?_
        cases n.1.findSome? fun y => y.bind fun m => F.install m.plan m.h z
        exacts [fun _ => rfl, rfl]
      | prove s w =>
        simp only [blindHost]; split
        exacts [fun _ => Hop.leaves_map _ fun _ => rfl, rfl]
    have a := lawWith_leaves l u x hx
    have b := h.1
    cases c <;> simp only [Bool.toNat_true, Bool.toNat_false] at this a b <;> omega
theorem hit_le (ho : ¬ once) (hh : U.Honest) (hc : U.Offset) {η : ℝ} (h0 : 0 ≤ η) (hs : U.Spread η) (E : Env (G ⊕ Z) (Two RG V))
    {B : Asker RG V St W (Proof O) α} {q n} (hB : B.Fits q n) : (Γ₀).hit E (U.numbering B) ≤ t * q * η := by
  rw [System.hit_eq, ← ((inner_same O F U ho hh hc B).map _).pr, Functor.map_map]
  refine E.pr_le_ofReal (by positivity) ?_
  rw [← mean_ind_true, Env.law_map, mean_map, Env.mean_law]
  refine mean_le _ fun u _ => le_trans (mean_mono _ fun r _ => ?_) ((scores O F U t hs E.answer B ([], [], []) u).trans
    (mean_le _ fun r hr => ?_))
  · by_cases c : ∃ c ∈ tries O F t (vis O F U r.1.2), right O F U r.1.2.1 c
    · obtain ⟨c, hc, e⟩ := c
      exact (ind_le_one _).trans ((ind_pos e).ge.trans (List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem hc)))
    refine (ind_neg fun ⟨x, hx, z, hz, g⟩ => c ?_).trans_le zero_le
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    let C := (number r.1.2.1).flatMap fun y => y.2.2.elim [] fun m => (F.guess m.σ m.π m.note z).map (key O F U y, ·)
    have c0 : (Γ₀).guess (inner O F U once t r.1.2).2.2.sim z = C.take t := by
      simp only [Ops.system, inner, List.flatMap_map]
      congr 2; funext y; cases y.2.2 <;> simp [Outer.hiding, Outer.numbered]
    rw [c0] at g
    refine ⟨(e.1, S.cut e.2.1.1.2.1), List.mem_flatMap.2 ⟨z, hz, ?_⟩, e, he, rfl, rfl⟩
    have := List.mem_map_of_mem (f := Prod.map Prod.fst id) g
    rw [List.map_take, List.map_flatMap] at this
    simp only [vis, number_map, List.flatMap_map]
    refine Eq.mp (congrArg (fun f => (e.1, S.cut e.2.1.1.2.1) ∈ ((number r.1.2.1).flatMap f).take t) ?_) this
    funext y; rcases y with ⟨k, e, _ | m⟩ <;> simp [key]
  · have a := asked_le O F U E.answer hB _ u r hr
    have b : (tries O F t r.1.2).length ≤ r.1.2.2.1.length * t := by
      rw [tries, List.length_flatMap]
      exact (List.sum_le_card_nsmul _ t (List.forall_mem_map.2 fun _ _ => List.length_take_le ..)).trans (by simp)
    have : ∀ x ∈ (tries O F t r.1.2).map (weight O F U (.ofReal η) []), x ≤ .ofReal η := List.forall_mem_map.2 fun _ _ => by simp [weight]
    refine (List.sum_le_card_nsmul _ _ this).trans ?_
    rw [List.length_map, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ← Nat.cast_mul, ENNReal.ofReal_natCast]
    gcongr
    simp only [vis, List.length_nil, zero_add] at a
    nlinarith
theorem numbering_fits {P : Type} {B : Asker RG V St W P α} {q n} (h : B.Fits q n) : (U.numbering B).Fits q n := by
  refine ⟨Law.calls_map.2 (lawCalls_mono (calls_serve_one (k := 1) (fun c k => ?_) h.1 0) (one_mul q).le),
    Law.calls_map.2 (lawCalls_mono (calls_serve_one (k := 1) (fun c k => ?_) h.2 0) (one_mul n).le)⟩ <;> cases c <;>
    simp only [Outer.numberHost] <;> (try split_ifs) <;>
    simp [Law.Calls, call, sample, Bind.bind, Prog.bind, Pure.pure, Functor.map]
theorem numbering_map {P β : Type} (f : α → β) (B : Asker RG V St W P α) : U.numbering (f <$> B) = f <$> U.numbering B := by
  simp only [Outer.numbering, serve_map, Functor.map_map]
end Fresh
open Fresh in
theorem freshZk : FreshZk := fun _ R _ _ O F _ _ _ U once t η ho hh hp hc h0 hs G RG B q n hB => by
  have key (E) : (O.system F U once t).zk E B ≤ max ((O.system F (Outer.numbered R).hiding once t).slack E (U.numbering B))
      ((O.system F (Outer.numbered R).hiding once t).slack E (U.numbering (Not <$> B))) + t * q * η := by
    have : (O.system F U once t).zk E B = (O.system F (Outer.numbered R).hiding once t).zk E (U.numbering B) := by
      rw [System.zk, System.zk, ← System.forget_watch _ true, ← System.forget_watch _ true, (real_same O F U ho hh hc B).pr,
        ← ((Padded.outer_same O F U ho hp B).map _).pr, ← ((inner_same O F U ho hh hc B).map _).pr, Functor.map_map, Functor.map_map]
    rw [this, numbering_map]
    exact (System.zk_le _ E _).trans (add_le_add le_rfl (hit_le O F U t ho hh hc h0 hs E hB))
  exact ⟨numbering_fits U hB, key, fun ν ε E h => (key _).trans (add_le_add (max_le (h G RG E _ q n (numbering_fits U hB))
    (h G RG E _ q n (numbering_fits U (hB.map _)))) le_rfl)⟩
theorem LeanForm.headed_ok (F : LeanForm) [Nonempty F.Head] (st : St → F.R.St) (rel : St → W → Prop) (x a) :
    let U := F.headed st rel x a
    U.Honest ∧ U.Padded ∧ U.Offset ∧ U.Spread (1 / (2 ^ Fintype.card F.Head - 1)) := by
  refine ⟨fun s w h y hy => ?_, fun s w _ l _ => ?_, fun s w _ y hy _ => ?_, fun s w _ b k => ?_⟩
  · obtain ⟨δ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact h.2 _
  · exact congrArg (fun μ => Rel.heard (S := F.S) F.R μ l) ((PMF.map_comp ..).trans (PMF.map_const ..))
  · obtain ⟨δ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact δ.2
  · simp only [← mean_ind, LeanForm.headed, mean_map, mean_const, ind_and, mean_mul]
    rw [mul_comm]
    gcongr
    have one : (1 : ℝ) < 2 ^ Fintype.card F.Head := one_lt_pow₀ one_lt_two Fintype.card_ne_zero
    have c : (Fintype.card {δ : Bits F.Head // δ ≠ 0} : ℝ) = 2 ^ Fintype.card F.Head - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]; simp [ZMod.card]
    rw [← c, one_div, ENNReal.ofReal_inv_of_pos (by rw [c]; linarith), ENNReal.ofReal_natCast]
    by_cases e : k = 0
    · exact mean_le _ fun δ _ => (ind_neg fun h => δ.2 (h.trans e)).trans_le zero_le
    · exact (mean_ind_mono _ fun δ _ h => Subtype.ext h).trans ((mean_ind_eq _ (⟨k, e⟩ : {δ : Bits F.Head // δ ≠ 0})).trans (unif_apply _)).le
theorem freshHead : FreshHead := fun F _ _ _ st rel x a ε hH hc h G RG E B q n hB => by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := F.headed_ok st rel x a
  rw [hH] at a₄
  have := (freshZk _ _ _ _ F.ops F.faker _ _ _ _ F.co.once F.t _ (by rw [hc]; exact id) a₁ a₂ a₃ (by norm_num) a₄ G RG B q n hB).2.2
    _ ε E h
  rwa [mul_one_div] at this
/-- The numbered form is an instance of the direct form of Theorem 3. -/
theorem numbered_direct : (Outer.numbered R).hiding.Direct (fun _ w => w) (·.2.2) :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ h => h.1, fun x w h => h.2 (w, x.2.2) ((PMF.mem_support_pure_iff _ _).2 rfl), fun _ _ _ => rfl⟩
end Vrf.Vole
