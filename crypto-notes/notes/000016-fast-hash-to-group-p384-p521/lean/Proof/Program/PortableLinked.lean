import Proof.Claims.Symbol
import Proof.Field.Heads
import Proof.Program.Portable384
import Proof.Program.Portable521
import Proof.Program.Runs
import Proof.SymbolText
/-! # The portable build keeps all contracts -/
namespace HashToGroup.Program
open Standards Sp800186 HashToGroup.Code Isa NistP.Word Isa.Word
open NistP.Shell (val sub word length_sub)

variable {p : ℕ} [NeZero p] {B R : Build} {F H : Calls} {S : Symbol.Field}

theorem value_eq : ∀ x, Symbol.value x = val 64 x
  | [] => rfl
  | _ :: x => congrArg _ (congrArg _ (value_eq x))

/-- The form of `Claim.symbol_384` and `Claim.symbol_521`. -/
def Decides (p : ℕ) [NeZero p] (n : ℕ) (S : Symbol.Field) : Prop :=
  ∀ x (a : GF p), x.length = n → Symbol.value x = a.val →
    Symbol.isSquare x S = mask (IS_SQUARE a) ∧ (Symbol.invertIsSquare x S).1 = mask (IS_SQUARE a) ∧
    (Symbol.invertIsSquare x S).2.length = n ∧ Symbol.value (Symbol.invertIsSquare x S).2 = a⁻¹.val

theorem symbols_of (M : Models B F S) (D : Decides p B.n S) : Symbols B F p := by
  have sym := fun x o (h : val 64 (sub x o B.n) < p) => D (sub x o B.n) (num p (sub x o B.n)) (length_sub ..)
    ((value_eq _).trans (Nat.mod_eq_of_lt h).symm)
  constructor <;> intro x <;> simp only [M x, Symbol.isSquare2] <;> parts
  · exact fun h => ⟨_, (sym x 0 h).1, fun _ => rfl⟩
  · intro h k i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals parts
    exacts [⟨_, (sym x 0 h).1, fun _ => rfl⟩, ⟨_, (sym x _ k).1, fun _ => rfl⟩]
  · intro h
    obtain ⟨-, a, b, c⟩ := sym x 0 h
    rw [word_right b, sub_left b]
    exact ⟨_, _, a, (value_eq _).symm.trans c, fun _ => ⟨rfl, rfl⟩⟩

/-- Runs that repeat the squaring of the field routines keep their contracts. -/
theorem runs_of_library (G : Fits B p) (Lb : Library B F p) {tight} (hp : B.n + B.n ≤ B.pair)
    (T : RunText B F B.n (call1 B F "fe_sqr") (fun a b => call1 B F "fe_mul" (a ++ b)) tight)
    (ht : ∀ a, B.loose a → a.length = B.n → B.Is 1 (tight a) (B.fe p a) ∧ (tight a).length = B.n) : Runs B F (side G) := by
  refine runs_of G T hp (fun a h l => ⟨?_, length_sub ..⟩) (fun a b h k l m => ⟨?_, length_sub ..⟩) ht
  · call c := Lb.sqr a
    rw [Program.sub_self l] at c
    exact c h
  · call c := Lb.mul (a ++ b)
    rw [sub_left l, sub_right l, Program.sub_self m] at c
    exact c h k

theorem RunText.carry {n sq mul tight} (T : RunText R H n sq mul tight) (e : R.pair = B.pair)
    (h : ∀ f ∈ ["run_sqr", "pair_load", "pair_store", "pair_mul", "pair_run_sqr"], B.own F f = R.own H f) :
    RunText B F n sq mul tight := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨h1 ▸ T.sqr, h2 ▸ T.load, h3 ▸ T.store, h4 ▸ e ▸ T.mul, h5 ▸ e ▸ T.sqr2⟩

theorem runText384 {H : Calls} (I : Implements H R384.code) :
    PortableText R384 H C384Runs.code.p384_run_sqr C384Runs.code.p384_pair_run_sqr :=
  ⟨rfl, ⟨by read I, by decide +kernel, by read I, fun _ => by kernel_rfl⟩,
    ⟨by read I, by decide +kernel, by read I, fun _ => by kernel_rfl⟩, by read I, by read I, by read I⟩

theorem runText521 {H : Calls} (I : Implements H R521.code) :
    PortableText R521 H C521Runs.code.p521_run_sqr C521Runs.code.p521_pair_run_sqr :=
  ⟨rfl, ⟨by read I, by decide +kernel, by read I, fun _ => by kernel_rfl⟩,
    ⟨by read I, by decide +kernel, by read I, fun _ => by kernel_rfl⟩, by read I, by read I, by read I⟩

theorem portable_linked384 {F} : Portable384 F → Linked B384 F P384.p := by
  rintro ⟨I, M, G, H, IG, IH, T, U, O⟩
  have Lb := library384 (B := B384) IG T
  have same : ∀ e ∈ inRuns384, call1 R384 H e.1 = call1 B384 F e.1 := fun e he => funext fun a => by
    rw [call1, call1, U e he, T e (by revert e; decide +kernel)]; rfl
  simp only [inRuns384, List.forall_mem_cons] at same
  have X := (runText384 IH).runText.carry (B := B384) rfl O
  rw [same.1, same.2.1, same.2.2.1] at X
  refine ⟨I, Lb, symbols_of M Claim.symbol_384, _, runs_of_library (W384.fits B384) Lb le_rfl X fun a _ l => ⟨?_, length_sub ..⟩⟩
  exact Program.sub_self l ▸ W384.tighten Lb a

theorem portable_linked521 {F} : Portable521 F → Linked B521 F P521.p := by
  rintro ⟨I, M, G, H, IG, IH, T, U, O⟩
  have Lb := library521 (B := B521) IG T
  have same : ∀ e ∈ inRuns521.take 2, call1 R521 H e.1 = call1 B521 F e.1 := fun e he => funext fun a => by
    rw [call1, call1, U e (List.mem_of_mem_take he), T e (by revert e; decide +kernel)]; rfl
  simp only [inRuns521, List.take, List.forall_mem_cons] at same
  have X := (runText521 IH).runText.carry (B := B521) rfl O
  rw [same.1, same.2.1] at X
  refine ⟨I, Lb, symbols_of M Claim.symbol_521, _, runs_of_library (W521.fits B521) Lb le_rfl X fun a h l => ⟨?_, length_sub ..⟩⟩
  have t := tighten521 IG a ((Program.sub_self l).symm ▸ h)
  rw [← U ("fe_tighten", _) (by decide +kernel), show sub a 0 9 = a from Program.sub_self l] at t
  exact t

open Symbol.Twin

theorem returned384 {F} (M : Models B384 F Symbol.P384) : Returned B384 F := fun x => by
  rw [(M x).1, (M x).2.1, (M x).2.2]
  exact ⟨returns_one (.inl rfl) One384.agrees _, returns_two (.inl rfl) Two384.agrees (length_sub ..) _,
    returns_inverse (.inl rfl) Inverse384.agrees _⟩

theorem returned521 {F} (M : Models B521 F Symbol.P521) : Returned B521 F := fun x => by
  rw [(M x).1, (M x).2.1, (M x).2.2]
  exact ⟨returns_one (.inr rfl) One521.agrees _, returns_two (.inr rfl) Two521.agrees (length_sub ..) _,
    returns_inverse (.inr rfl) Inverse521.agrees _⟩

end HashToGroup.Program
