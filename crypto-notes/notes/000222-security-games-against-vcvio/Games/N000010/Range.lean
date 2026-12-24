import Frm.EvRsa
import Games.N000010.Cma
/-! `Frm.cma` when the answers of the oracle come from a list that does not cover their type, as the numbers of RSA-FDH do. -/
open Games.Rational Skel.Dist
namespace Games.N000010
variable {Q A A' A'' α K Pb In Out HX HY HZ : Type}

/-- The program that reads its answers through `ι`. -/
def along (ι : A' → A) : Prog Q A α → Prog Q A' α
  | .ret a => .ret a
  | .ask q k => .ask q fun a => along ι (k (ι a))
  | .coin d k => .coin d fun b => along ι (k b)

theorem along_back {ι : A' → A} {ρ : A → A'} (h : ∀ a, ρ (ι a) = a) (T : Prog Q A' α) : along ι (along ρ T) = T := by
  induction T <;> simp_all [along]

theorem along_budget (ι : A' → A) (w : Q → ℕ) (T : Prog Q A α) (n) (h : T.Budget w n) : (along ι T).Budget w n := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih _ _ (h.2 _)⟩
  | coin d k ih => exact fun b s => ih b _ (h b s)

theorem run_along {σ τ : Type} {ι : A' → A} {st : Step σ Q A} {st' : Step τ Q A'} {φ : τ → σ}
    (h : ∀ s q G, (st (φ s) q).E G = (st' s q).E fun r => G (ι r.1, φ r.2)) (T : Prog Q A α) (s G) :
    (T.run st (φ s)).E G = ((along ι T).run st' s).E fun r => G (r.1, φ r.2) := by
  induction T generalizing s with
  | ret a => simp only [along, run, E_pure]
  | ask q k ih => simp only [along, run, E_bind, h, ih]
  | coin d k ih => simp only [along, run, E_bind, ih]

theorem lazy_along [DecidableEq HX] (ι : HY → HZ) (u : List HY) (τ : Table HX HY) (x G) :
    (lazy (u.map ι) (τ.map (Prod.map id ι)) x).E G = (lazy u τ x).E fun r => G (ι r.1, r.2.map (Prod.map id ι)) := by
  have : look (τ.map (Prod.map id ι)) x = (look τ x).map ι := by
    induction τ with
    | nil => rfl
    | cons p τ ih => by_cases e : p.1 = x <;> simp [look, e, ← ih]
  rw [lazy, lazy, this]
  cases look τ x with
  | some y => simp only [Option.map_some, E_pure]
  | none => simp only [Option.map_none, E_map, E_unif, List.length_map, lsum_eq, List.map_map]; rfl

/-- The algorithm and the verifier that read the oracle through `ι`. -/
def algAlong (ι : HY → HZ) (F : Frm.Alg K Pb In Out HX HZ) : Frm.Alg K Pb In Out HX HY := ⟨F.gen, F.pub, fun k m => along ι (F.eval k m)⟩
def vfAlong (ι : HY → HZ) (vf : Pb → In → Out → Prog HX HZ Bool) : Pb → In → Out → Prog HX HY Bool := fun p m s => along ι (vf p m s)

/-- The game with answers from the image of a list is the game with answers from the list, read through the map. -/
theorem cma_along (ι : HY → HZ) (F : Frm.Alg K Pb In Out HX HZ) (vf) (u : List HY) (B) :
    Frm.cma F vf (u.map ι) B = Frm.cma (algAlong ι F) (vfAlong ι vf) u fun pk => along (Sum.map ι id) (B pk) := by
  classical
  simp only [Frm.cma, Skel.Prog.out, Skel.Dist.Pr, E_map, E_bind, E_pure, E_run_bind, algAlong, vfAlong]
  refine E_congr _ fun k => ?_
  rw [show ([] : Table HX HZ) = List.map (Prod.map id ι) ([] : Table HX HY) from rfl]
  generalize B (F.pub k) = T, ([] : List In) = l, ([] : Table HX HY) = τ
  induction T generalizing l τ with
  | ret o =>
    by_cases h : o.1 ∈ l <;> simp only [along, via, run, E_pure, h, if_true, if_false]
    exact run_along (lazy_along ι u) ..
  | ask q k ih =>
    rcases q with x | m <;> simp only [along, via, Comp.call, E_run_bind, E_run_map, run, E_bind, E_pure]
    · rw [lazy_along]; exact E_congr _ fun r => ih _ l _
    · rw [run_along (lazy_along ι u)]; exact E_congr _ fun r => ih _ _ _
  | coin d k ih => simp only [along, via, run, E_bind]; exact E_congr _ fun b => ih _ _ _

/-- RSA-FDH with keys `(d, N, e)`, whose hash values are read as numbers through `ι`. -/
def rsaFdh (ι : HY → ℕ) (gen : Skel.Dist (ℤ × ℤ × ℤ)) (enc : ℕ × ℕ → In → HX) : Rational.Scheme HX HY In (ℕ × ℕ) (ℤ × ℤ × ℤ) ℕ where
  keygen := .coin gen fun k => .ret ((k.2.1.toNat, k.2.2.toNat), k)
  sign _ k m := .ask (enc (k.2.1.toNat, k.2.2.toNat) m) fun h => .ret (ι h ^ k.1.toNat % k.2.1.toNat)
  verify p m σ := .ask (enc p m) fun h => .ret (decide (σ < p.1 ∧ σ ^ p.2 % p.1 = ι h % p.1))

open Classical in
/-- The note's game for RSA-FDH, with these numbers as answers, is the forgery game of that scheme. -/
theorem rsa_eq (ι : HY → ℕ) (gen) (enc : ℕ × ℕ → In → HX) (u : List HY) (B) :
    Frm.cma (Frm.Ev.fdh gen enc) (Frm.Ev.rsaVf enc) (u.map ι) B =
      chance u ((rsaFdh ι gen enc).forge (fresh false) fun pk => along (Sum.map ι id) (B pk)) := by
  rw [cma_along, cma_eq]; rfl

theorem rsa_total (ι : HY → ℕ) {gen} (hg : gen.mass = 1) (enc : ℕ × ℕ → In → HX) : (rsaFdh ι gen enc).Total :=
  ⟨And.intro hg fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

end Games.N000010
