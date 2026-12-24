import FlatFormatsFromGateTables
import IidPinRowCertificate
import StateRestorationGrinding
import RefusingVerifierTrees

/-! The flat proof, closed: raw pin coins, strata, grinding, state restoration. -/
open Polynomial Finset Module
namespace SampledLists
open UniformProbability (Pr)
namespace Pt
variable {α β : Type}
/-- grinding with g ε bits at a round of error ε -/
def grindL (N : Type) (rej : α) (g : ℚ → ℕ) : Pt α → Pt α
  | ret a => ret a
  | round ε M C fin k => round (ε / 2 ^ g ε) (M × N) (C × Fin (2 ^ g ε))
      (@instFintypeProd _ _ fin _) fun m c => if (c.2 : ℕ) = 0 then grindL N rej g (k m.1 c.1) else ret rej
theorem Holds.grindL {P : α → Prop} (N : Type) {rej : α} (hr : P rej) (g) {t : Pt α} (h : Holds P t) :
    Holds P (grindL N rej g t) := by
  induction h with
  | ret h => exact .ret h
  | @round ε M C fin k bad h1 _ ih =>
    refine .round (fun m c => bad m.1 c.1 ∧ (c.2 : ℕ) = 0) (fun m => ?_) fun m c hc => ?_
    · exact (Pr_grind (bad m.1) _).le.trans (div_le_div_of_nonneg_right (h1 _) (by positivity))
    · split_ifs with e
      exacts [ih _ _ fun b => hc ⟨b, e⟩, .ret hr]
/-- all labels lie in S -/
inductive LabS (S : List ℚ) : Pt α → Prop
  | ret {a} : LabS S (ret a)
  | round {ε M C fin k} : ε ∈ S → (∀ m c, LabS S (k m c)) → LabS S (round ε M C fin k)
theorem LabS.bind {S} {t : Pt α} {f : α → Pt β} (h : LabS S t) (hf : ∀ a, LabS S (f a)) : LabS S (t.bind f) := by
  induction h with
  | ret => exact hf _
  | round h _ ih => exact .round h ih
theorem LabS.grindL {S e} (N : Type) (rej : α) {g : ℚ → ℕ} (hg : ∀ ε ∈ S, ε / 2 ^ g ε ≤ e) {t : Pt α}
    (h : LabS S t) : Lab e (grindL N rej g t) := by
  induction h with
  | ret => exact .ret
  | round h _ ih =>
    refine .round (hg _ h) fun m c => ?_
    split_ifs
    exacts [ih _ _, .ret]
def coin : Pt α → Type
  | ret _ => Empty
  | round _ _ C _ _ => C
open Classical in
/-- the first coin is drawn from C'; V refuses it off the image of f -/
noncomputable def widen (rej : α) (C' : Type) [fc : Fintype C'] : (t : Pt α) → (t.coin → C') → Pt α
  | ret a, _ => ret a
  | round ε M _ _ k, f => round ε M C' fc fun m c' => if h : ∃ c, f c = c' then k m h.choose else ret rej
theorem widen_ok {P : α → Prop} {rej : α} (hr : P rej) {C' : Type} [Fintype C'] {S} {t : Pt α}
    {f : t.coin → C'} (hf : Function.Injective f) (h : Holds P t ∧ LabS S t) :
    Holds P (widen rej C' t f) ∧ LabS S (widen rej C' t f) := by
  cases t with
  | ret a => exact h
  | round ε M C fin k =>
    refine ⟨h.1.refuse hf (fun m c => ?_) fun m c' n => ?_, ?_⟩
    · have e : ∃ c', f c' = f c := ⟨c, rfl⟩
      exact (dif_pos e).trans (congrArg (k m) (hf e.choose_spec))
    · split_ifs with z
      exacts [absurd z (not_exists.2 n), .ret hr]
    · cases h.2 with | round a b => ?_
      refine .round a fun m c => ?_
      split_ifs
      exacts [b _ _, .ret]
end Pt

namespace BuiltInstances
open Pt MaskedFront FlatSoundness Fold PinProtocolCounts
variable {F K G Row Z I X U ι J Ω : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra Z2 F]
  [Algebra Z2 K] [Algebra F K] [IsScalarTower Z2 F K] [Fintype G] [DecidableEq G] [Fintype Row]
  [DecidableEq Row] [Fintype Z] [DecidableEq Z] [Fintype I] [Fintype U] [DecidableEq U] [Fintype ι]
  [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype Ω] {l hc m n r q lh : ℕ}
lemma lab_iter {S ε M} (h : ε ∈ S) : ∀ l u (v : K), LabS S (iter ε M l u v)
  | 0, _, _ => .ret
  | l + 1, _, _ => .round h fun _ _ => (lab_iter h l _ _).bind fun _ => .ret
lemma lab_draws {S ε g} (h : ε ∈ S) : ∀ n, LabS S (draws K ε g n)
  | 0 => .ret
  | n + 1 => .round h fun _ _ => (lab_draws h n).bind fun _ => .ret
lemma lab_runs {W H : Type} [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H] {S}
    {Ls : ℕ → FlatSoundness.Lay K W H l} (h : 2 / (Fintype.card K : ℚ) ∈ S) (h' : ∀ i, (Ls i).εt ∈ S) :
    ∀ d s, LabS S (FlatSoundness.runs Ls d s)
  | 0, _ => .ret
  | d + 1, _ => LabS.bind ((lab_iter h _ _ _).bind fun _ => (lab_iter h _ _ _).bind fun _ =>
      .round (h' d) fun _ _ => .ret) (lab_runs h h' d)

/-- row i sits at the base-4 digits of i, top digit first; the pin side runs over all indices < M -/
structure Rows4 (r lh : ℕ) where
  M : ℕ
  h1 : r ≤ M
  h2 : M ≤ 4 ^ lh
def num4 (u : Fin lh → Fin 4) : ℕ := finFunctionFinEquiv fun b => u b.rev
def Rows4.dig (N : Rows4 r lh) (i : Fin r) (b : Fin lh) : Fin 4 :=
  finFunctionFinEquiv.symm (i.castLE (N.h1.trans N.h2)) b.rev
lemma Rows4.num (N : Rows4 r lh) (i) : num4 (N.dig i) = i := by simp [num4, dig]
lemma Rows4.inj (N : Rows4 r lh) : Function.Injective N.dig := fun a b e =>
  Fin.ext (by rw [← N.num a, e, N.num])
/-- V's B side: φ_j on all indices < M, ψ on rows -/
noncomputable def Rows4.Bx (N : Rows4 r lh) {St H Qs b} (P : XP F (Fin r) J K (Fin 0) Ω X St H Qs b)
    (φ : Ω → J → ℕ → K) (ω : Ω) (_ : J → K) (s : St) (ζ : K) (_ : Rt P.T ζ) (c : (J → K) × Rt P.T ζ) (x : F)
    (u : Fin lh → Fin 4) : K :=
  ∑ j, c.1 j * ((if num4 u < N.M then φ ω j (num4 u) else 0) / (algebraMap F K x - P.ξ ω j)) +
    P.ev ζ (c.2 * Function.extend N.dig (P.psi s ζ) 0 u) x / (algebraMap F K (P.T.eval x) - ζ)
lemma Rows4.hB (N : Rows4 r lh) {St H Qs b} [Fintype Qs] (P : XP F (Fin r) J K (Fin 0) Ω X St H Qs b) {φ}
    (h : ∀ ω j i, P.φ ω j i = φ ω j i.1) (ω y0 s ζ y' c x i) :
    N.Bx P φ ω y0 s ζ y' c x (N.dig i) = P.Cv ω y0 s ζ y' c x (some i) := by
  simp only [Bx, XP.Cv, N.num, i.2.trans_le N.h1, ite_true, N.inj.extend_apply, Option.elim, h]

variable (S : Shape F K G Row Z I (Fin r) X U l hc m n) (ka : Basis (Fin 4) F K) (A : Fin q → Finset F)
  (r4 : Rows4 r lh)
variable (ι) in
open Classical in
/-- the flat proof as an oracle proof, k = 4 mu J + q + 1; the leaf says: accepted ⟹ the extracted cells are a witness -/
noncomputable def fl (ξ a : Ω → J → K) (a0 : ℕ) (εp εg εQ : ℚ) : Pt Prop :=
  let D := S.fd ξ (fun ω j i => a ω j ^ (i.1 / 4) * ka ⟨i.1 % 4, by omega⟩)
    fun Q : ∀ s, A s => univ.image fun s => (Q s).1
  D.xp.ytree ι (ka.coord 0) (fun Q s => (Q s).1) r4.dig
    (r4.Bx D.xp fun ω j i => a ω j ^ (i / 4) * ka ⟨i % 4, by omega⟩) (fun _ => True) (4 * 2 ^ m * n + (q + 1) - 1) a0 εp
    ((8 * n + 2 : ℕ) / Fintype.card K) εg εQ (q / Fintype.card K) (6 / Fintype.card K) fun st good acc π =>
      let om := D.sym (Om D.P0.T D.P0.Xc D.t0 π)
      good → acc → (S.τ st).Rel (S.bits om) om
def labels (n q : ℕ) (εp εg εQ : ℚ) : List ℚ :=
  εp :: εg :: εQ :: 0 :: [1, 2, 4, 6, 10, (q : ℚ), (8 * n + 2 : ℕ)].map (· / (2 ^ 128 : ℕ))

theorem fl_ok {ξ a : Ω → J → K} {a0 : ℕ} {εp εg εQ : ℚ} (hq : 0 < q) (hm : q + 1 ≤ 2 ^ m)
    (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
    (hQ : (((a0 - 1 : ℕ) : ℚ) / q) ^ q / ∏ s, ((A s).card : ℚ) ≤ εQ)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin 1 → F) ξ
      (fun ω j (i : Fin r) => a ω j ^ (i.1 / 4) * ka ⟨i.1 % 4, by omega⟩) x v (4 * 2 ^ m * n + (q + 1) - 1) a0 4 3 εp εg) :
    Holds id (fl ι S ka A r4 ξ a a0 εp εg εQ) ∧ LabS (labels n q εp εg εQ) (fl ι S ka A r4 ξ a a0 εp εg εQ) := by
  classical
  have hn := S.hn
  constructor
  · have := walletSound_parts (S.fmt ξ _ fun Q : ∀ s, A s => univ.image fun s => (Q s).1) (pr := ka.coord 0)
      (pt := fun Q s => (Q s).1) (εQ := εQ) (gd := fun _ => True) (r4.hB _ (φ := fun ω j i => a ω j ^ (i / 4) *
        ka ⟨i % 4, by omega⟩) fun _ _ _ => rfl) (fun e => by simpa using LinearMap.congr_fun e (ka 0)) r4.inj
      (fun Q u => mem_image.trans (by simp)) le_rfl le_rfl le_rfl (A_gen S.hF S.hK S.het) (by norm_num) hpin
      (by norm_num) (fun _ h => gen_th _ (A_gen S.hF S.hK h)) (fun T hT => (UniformProbability.Pr_mono fun Q h s =>
        h (mem_image_of_mem _ (mem_univ s))).trans ((query_strat A hA (by simpa) T hT).trans (by simpa using hQ)))
      (le_trans (by positivity) hQ)
    simp only [Shape.rel] at this
    unfold fl
    rw [← fl_deg (mu := 2 ^ m) (ta := q + 1) (by omega) (by omega) hm]
    exact this
  · rw [labels, ← cardK S.hF S.hK]
    refine .round (by simp) fun _ _ => .round (by simp) fun _ _ => LabS.bind (LabS.bind
      ((lab_draws (ε := 10 / _) (by simp) _).bind fun _ => .round (ε := 4 / _) (by simp) fun _ _ =>
        (lab_runs (by simp) (fun _ => show (4 : ℚ) / _ ∈ _ by simp) _ _).bind fun _ =>
          (lab_iter (by simp) _ _ _).bind fun _ => (lab_iter (by simp) _ _ _).bind fun _ => .ret)
      fun _ => (lab_iter (ε := 1 / _) (by simp) _ _ _).bind fun _ => .ret) fun _ => .round (by simp) fun _ _ => ?_
    split_ifs
    · exact .round (by simp) fun _ _ => .round (by simp) fun _ _ => .round (by simp) fun _ _ =>
        (lab_iter (by simp) _ _ _).bind fun _ => .ret
    · exact .ret

lemma pack_ind (t : ℕ) : LinearIndependent F fun i : {i : Fin r // i.1 / 4 = t} => ka ⟨i.1.1 % 4, by omega⟩ :=
  ka.linearIndependent.comp (fun i : {i : Fin r // i.1 / 4 = t} => (⟨i.1.1 % 4, by omega⟩ : Fin 4))
    fun a b e => Subtype.ext (Fin.ext (by
      have := congrArg Fin.val e; have := a.2; have := b.2; simp only at *; omega))

variable {N0 a0 w l0 l1 p : ℕ} {εQ e : ℚ} (hq : 0 < q) (hm : q + 1 ≤ 2 ^ m) (hr : r ≤ 4 * w)
  (hι : Fintype.card ι = N0) (hA : Pairwise fun s s' => Disjoint (A s) (A s'))
  (hQ : (((a0 - 1 : ℕ) : ℚ) / q) ^ q / ∏ s, ((A s).card : ℚ) ≤ εQ) (g : ℚ → ℕ) (he : 0 ≤ e)
  (hg : ∀ ε ∈ labels n q (1 / 2 ^ l0) (1 / 2 ^ l1) εQ, ε / 2 ^ g ε ≤ e) (Nn : Type)
include hq hm hr hι hA hQ he hg
/-- (ξ_j, a_j) uniform in K², ξ_j refused in GF(2^64) -/
theorem top_iid (H : CertI N0 (4 * 2 ^ m * n + (q + 1)) a0 32 4 1 w l0 l1 4 3 p (2 ^ 128 - 2 ^ 64)) {t v}
    (hv : SRVal id [grindL Nn True g (widen True (Fin p → K × K) (fl ι S ka A r4
      (fun (ω : Fin p → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) a0 (1 / 2 ^ l0) (1 / 2 ^ l1) εQ)
      fun (ω : Fin p → Aset K × K) j => ((ω j).1.1, (ω j).2))] t v) : v ≤ t * e := by
  have := widen_ok (rej := True) trivial (f := fun (ω : Fin p → Aset K × K) j => ((ω j).1.1, (ω j).2))
    (t := fl ι S ka A r4 (fun (ω : Fin p → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) a0 _ _ εQ)
    (fun a b z => funext fun j => Prod.ext (Subtype.ext (congrArg Prod.fst (congrFun z j)))
      (congrArg Prod.snd (congrFun z j) :))
    (fl_ok S ka A r4 hq hm hA hQ (H F ι _ K _ _ _ (cardF S.hF) S.hK hι (fun i => by omega) (pack_ind ka)
      (fun _ => A_deg S.hF S.hK) (A_card S.hF S.hK)))
  exact sr_sound he hv fun _ ht => List.mem_singleton.1 ht ▸ ⟨this.1.grindL Nn trivial g, this.2.grindL Nn _ hg⟩
end BuiltInstances
end SampledLists
#print axioms SampledLists.BuiltInstances.top_iid
