import HvzkSimulation
import CosetLeafHiding.SaltedChallenges
/-! The abstract model of the binary-field protocol, compiled with coset leaves. -/
open Finset Classical HashProofs HashProofs.CompileCore HashProofs.AdaptiveIndist
set_option linter.unusedSectionVars false
namespace CosetLeafInstance

section
variable {K F Row Main Qp Mk Pa Pm Pu I J X Msg C : Type}
  [Field K] [Field F] [Algebra K F] [Module (ZMod 2) F] [Fintype K] [Fintype F]
  [Fintype Row] [Fintype Main] [Fintype Qp] [Fintype Mk] [Fintype Pa] [Fintype Pm] [Fintype Pu]
  [Fintype I] [Fintype J] [Fintype X] {R : ℕ}

/-- What all provers share: the code (leaf x is the symbol at ten x, packed into R words), and the
rules that read the opened positions and leaves off the messages. -/
structure Format (K F Row Main Qp Mk Pa Pm Pu I X Msg : Type) [Field K] (R : ℕ) where
  bit : K ≃+ (I → ZMod 2)
  pack : ((Row → K) × F) ≃ (Fin R → K)
  ten : X → Pos Main Qp Mk Pa Pm Pu → K
  q0 : Qp
  ten_q0 : ∀ x, ten x (.inl (.inr (.inl q0))) = 1
  op : List Msg → X → Bool
  an : List Msg → X → Fin R → K

/-- One request: a statement's rules, and a prover for each of two tables w b.  At good challenges
the messages encode the view of the model, and opened leaves are the sealed ones. -/
structure Request (Φ : Format K F Row Main Qp Mk Pa Pm Pu I X Msg R) (J C : Type) [Fintype J] where
  n : ℕ
  good : List C → Prop
  ch : List C → Chal K F Row Main Qp Mk Pa Pm Pu I J
  enc : List C → (I → F) × (Pa → F) × (Pm → F) × F × F × (Pos Main Qp Mk Pa Pm Pu → F) ×
    (J → (Row → K) × F) → List Msg
  w : Bool → Main → Row → K
  W : Bool → List C → Wit K F Row Main Mk Pa Pm I
  P : Bool → Coins K F Row Main Qp Mk Pa Pm Pu → List C → Msg
  table : ∀ b cs, (W b cs).w = w b
  isGood : ∀ cs, good cs → Good (ch cs)
  complete : ∀ b cs, good cs → Complete Φ.bit (ch cs) (W b cs)
  run : ∀ b r cs, cs.length = n → good cs → fed (P b r) cs = enc cs (view Φ.bit (ch cs) (W b cs) r)
  opens : ∀ b r cs x, Φ.op (fed (P b r) cs) x →
    Φ.an (fed (P b r) cs) x = Φ.pack (sym (Φ.ten x) (w b) r)

variable {Φ : Format K F Row Main Qp Mk Pa Pm Pu I X Msg R}

/-- the prover for table w b, as an IOP with one sealed round -/
def Request.iop (q : Request Φ J C) (b : Bool) :
    IOP1 C Φ.op Φ.an (Coins K F Row Main Qp Mk Pa Pm Pu) where
  msg := q.P b
  leaf r x := Φ.pack (sym (Φ.ten x) (q.w b) r)
  hans := q.opens b
  leaf_uniform x g := by
    have u := sym_unif (F := F) (Φ.ten x) Φ.q0 (Φ.ten_q0 x) (q.w b)
    have c1 := cardV_pos (V := Coins K F Row Main Qp Mk Pa Pm Pu)
    have c2 := cardV_pos (V := (Row → K) × F)
    rw [← Φ.pack.sum_comp, ← Fintype.card_congr Φ.pack, div_eq_div_iff c1.ne' c2.ne',
      ← sum_fiberwise univ (sym (Φ.ten x) (q.w b)), sum_mul, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_congr rfl (g := fun _ => g (Φ.pack m)) fun r hr => by rw [(mem_filter.mp hr).2], sum_const,
      nsmul_eq_mul, ← u m]
    push_cast
    rw [mul_comm (g _), mul_right_comm]
    congr!

theorem Request.pwi (q : Request Φ J C) (b b' : Bool) :
    PWI (fun v => q.good v.2) q.n
      (fun _ => 1 / (Fintype.card (Coins K F Row Main Qp Mk Pa Pm Pu) : ℝ)) (q.iop b).msg
      (fun _ => 1 / (Fintype.card (Coins K F Row Main Qp Mk Pa Pm Pu) : ℝ)) (q.iop b').msg := by
  intro v hn hg
  simp only [pFed, Request.iop, q.run _ _ _ hn hg, ← sum_filter, sum_const]
  congr 1
  convert instance_view_law Φ.bit _ _ _ (q.isGood _ hg) (q.complete b _ hg) (q.complete b' _ hg)
    (q.enc v.2) v.1

/-- m attempts, each on a request chosen from all earlier outputs.  Leaf hashes h and challenge functions
S may read a fresh public nonce, S also the opened salts, and the test φ is arbitrary.  The key is Toeplitz, on salts
encoded by any injective ι; reversing the entries gives the Hankel key. -/
theorem instance_hiding {N V Z : Type} [Fintype N] [Nonempty N] [Fintype V] [Nonempty V] [Fintype Z]
    {e : ℕ}
    (ι : V → Fin e → K) (hι : Function.Injective ι)
    (q : List (N × Out1 Msg C X V (Fin (R + e - 1) → K) Z) → Request Φ J C)
    (h : _ → N → X → (Fin R → K) × V → Z)
    (S : _ → N → _ → (X → Z) → List Msg → (X → Option V) → C) (m : ℕ) (φ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    let world := fun b => seq (fun l => withNonce fun ν => ((q l).iop b).real (fun k s => toep k (ι s))
      (fun _ k => k) (h l ν) (S l ν) (q l).n fun v => (q l).good v.2) m [] φ
    |world false - world true|
      ≤ √(2 * m * Fintype.card X * (((Fintype.card Z : ℝ) - 1) / Fintype.card V)) := by
  intro world
  have a := fun b => compilation_nonce (fun k s => toep k (ι s)) (fun _ k => k) h S (fun l => (q l).n)
    (fun l v => (q l).good v.2) (fun l => (q l).iop b) (fun l => (q l).iop false) (fun _ _ => rfl)
    (fun l => (q l).pwi b false) _ (fun l ν x => leaf_hiding_toeplitz ι hι (h l ν x)) m φ h0 h1
  have e : ∀ t : ℝ, √(2 * t) = √(t / 2) + √(t / 2) := fun t => by
    rw [show 2 * t = 2 ^ 2 * (t / 2) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  rw [mul_assoc, mul_assoc, e]
  exact (abs_sub_le _ _ _).trans (add_le_add (a false) ((abs_sub_comm _ _).le.trans (a true)))
end

/-! A closed instance over GF(2): two table entries with sum 1, two leaves, of which the first
challenge opens one.  A message is a position with the view. -/
section Example
abbrev B := ZMod 2
abbrev P2 := Pos Bool Unit Unit Unit Unit Unit
abbrev V2 := (Unit → B) × (Unit → B) × (Unit → B) × B × B × (P2 → B) × (Unit → (Unit → B) × B)

/-- leaf x reads the mask at Q and table entry x -/
def ten2 (x : Bool) : P2 → B
  | .inl (.inl p) => if p = x then 1 else 0
  | .inl (.inr (.inl _)) => 1
  | _ => 0
def pack2 : ((Unit → B) × B) ≃ (Fin 2 → B) :=
  ((Equiv.funUnique Unit B).prodCongr (.refl B)).trans (finTwoArrowEquiv B).symm
noncomputable def format2 : Format B B Unit Bool Unit Unit Unit Unit Unit Unit Bool (Option (Bool × V2)) 2 :=
  ⟨(AddEquiv.funUnique Unit B).symm, pack2, ten2, (), fun _ => rfl,
    fun ms x => (ms.headD none).any (·.1 == x),
    fun ms _ => (ms.headD none).elim 0 fun m => pack2 (m.2.2.2.2.2.2.2 ())⟩
/-- the claim is w false + w true + W[p*] = (sent value + 1) + its pad -/
def chal2 (x : Bool) : Chal B B Unit Bool Unit Unit Unit Unit Unit Unit Unit where
  l1 := 1
  l2 := 1
  l3 := 1
  wt _ _ := 1
  e _ := 1
  A' | .inl (.inl _) => 1 | .inl (.inr (.inr (.inr _))) => 1 | _ => 0
  B | .inr (.inr (.inl _)) => 1 | _ => 0
  ten _ := ten2 x
  T _ _ m := m () + 1
def wit2 (b : Bool) : Wit B B Unit Bool Unit Unit Unit Unit :=
  ⟨fun p _ => if p = b then 1 else 0, fun _ => if b then 1 else 0, fun _ => if b then 1 else 0,
    fun _ star _ _ => star ()⟩

noncomputable def request2 : Request format2 Unit Bool where
  n := 2
  good _ := True
  ch cs := chal2 (cs.getLastD false)
  enc cs v := [some (cs.getLastD false, v), none]
  w b := (wit2 b).w
  W b _ := wit2 b
  P b r cs := cs.getLast?.map fun x => (x, view format2.bit (chal2 x) (wit2 b) r)
  table _ _ := rfl
  isGood _ _ := ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero,
    fun y => ⟨fun _ _ => y, by simp [chal2]⟩, fun y => ⟨fun _ => y, by simp [chal2, comb]⟩,
    fun _ => rfl, fun _ => rfl, fun y => ⟨fun _ => y (), fun _ => by simp [chal2, ten2]⟩⟩
  complete b _ _ c := by
    have two : ∀ x y : B, 1 + x = x + y + 1 + y := by decide
    cases b <;> simp [chal2, wit2, fW, comb, Wm, Gm, msg, Fintype.sum_sum_type] <;> exact two _ _
  run b r cs hn _ := by
    obtain ⟨c₂, c₁, rfl⟩ := List.length_eq_two.mp hn
    rfl
  opens b r cs x h := by
    cases cs with
    | nil => simp [format2, fed] at h
    | cons c cs =>
      cases e : cs.getLast? with
      | none => simp [format2, fed, e] at h
      | some y =>
        obtain rfl : y = x := by simpa [format2, fed, e] using h
        simp [format2, fed, e, view, chal2]

/-- the two tables differ, and every run opens the leaf that its first challenge names -/
theorem request2_opens : request2.w false ≠ request2.w true ∧
    ∀ b r c₂ c₁, format2.op (fed (request2.P b r) [c₂, c₁]) c₁ :=
  ⟨fun h => absurd (congrFun (congrFun h true) ()) (by decide),
    fun _ _ _ _ => by simp [format2, request2, fed]⟩
end Example

#print axioms instance_hiding
#print axioms request2_opens
end CosetLeafInstance
