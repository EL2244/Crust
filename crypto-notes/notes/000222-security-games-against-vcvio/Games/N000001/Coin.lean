import Common.Coin
import Games.N000001.Prog
/-! The programs with uniform coins of note 000001 are the programs with dice, and the forms whose only oracle is the hash are the lazy oracle. -/
open Sylvanite Common Classical
namespace Games.N000001
variable {Q α : Type} {R : Q → Type}

def coins : Coin.Prog Q R α → Dice Q R α
  | .ret a => .pure a
  | .coin n k => .unif n fun i => coins (k i)
  | .ask x k => .query x fun r => coins (k r)

def uncoins : Dice Q R α → Coin.Prog Q R α
  | .pure a => .ret a
  | .unif n k => .coin n fun i => uncoins (k i)
  | .query x k => .ask x fun r => uncoins (k r)

/-- The two types are isomorphic. -/
theorem coins_bijective : Function.Bijective (coins : Coin.Prog Q R α → _) :=
  Function.bijective_iff_has_inverse.2 ⟨uncoins, fun p => by induction p <;> simp_all [coins, uncoins],
    fun p => by induction p <;> simp_all [coins, uncoins]⟩

/-- `Calls` is `AtMost`. -/
theorem coins_calls (o : Q → Bool) (p : Coin.Prog Q R α) (n) : p.Calls o n ↔ (coins p).AtMost o n := by
  induction p generalizing n with
  | ask x k ih => cases h : o x <;> simp [Coin.Prog.Calls, coins, Faest.Prog.AtMost, h, ih]
  | _ => simp_all [Coin.Prog.Calls, coins, Faest.Prog.AtMost]

theorem upd (T : Bytes → Option Out) (x o) : Function.update T x o = @Function.update _ _ (fun _ _ => propDecidable _) T x o := by congr!

theorem law_lazy (p : P α) (T) : Common.law p T = lazy (fun _ => unif Out) p T := by
  induction p generalizing T with
  | ask x k ih => simp only [Common.law, lazy, ih, upd]; cases T x <;> rfl
  | _ => simp_all [Common.law, lazy]

/-- `Pr` with the hash as the only oracle. -/
theorem hash_pr (p : P Prop) : Common.Pr p = (rom (fun _ => unif Out) (bit (up p)) true).toReal := by
  rw [← law_random, ← pr_eq, Env.Pr, law_eq, law_random (i := fun _ _ => propDecidable _), Common.Pr, law_lazy]
  exact congrArg (fun p : PMF Prop => (p True).toReal) (lazy_eq _ p [])

/-- The same for programs with coins. -/
theorem coin_pr (p : Coin.P Bool) : Coin.Pr p = (rom (fun _ => unif Out) (dice (coins p)) true).toReal := by
  have (p : Coin.P Bool) (T) : Coin.law p T = Common.law (down (dice (coins p))) T := by
    induction p generalizing T with
    | ask x k ih => simp only [Coin.law, coins, dice, down, Common.law, ih]; cases T x <;> congr!
    | _ => simp_all [Coin.law, coins, dice, down, Common.law]
  rw [Coin.Pr, this, law_lazy, ← law_random, law_random (i := fun _ _ => propDecidable _)]
  exact congrArg (fun p : PMF Bool => (p true).toReal) ((lazy_eq _ _ []).trans (by rw [up_down]; rfl))

end Games.N000001
