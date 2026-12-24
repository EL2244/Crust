import PRFDepth.Constructions.Attacks
import PRFDepth.Constructions.LazySampling
/-! # From one sample of the generator to many, and to a whole table -/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Function

variable {α : Type} {m : ℕ → ℕ} {G : Game m} [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] {e : α → Tree}
  {w : α → G.World} {k p : α → ℕ} (hk : PTime e k) (hm : PTime e fun a => m (k a)) (hp : PTime e p)

include hk hm hp in
/-- **Many samples.** A test of `p` independent outputs of the generator is a test of one. In the hybrid `i`, the first `i`
samples are uniform. -/
theorem Exploits.samples (D : ∀ a, (Fin (p a) → Str (m (k a))) → Bool)
    (hD : OTime (ext e fun a => Fin (p a) → Str (m (k a))) (fun q => D q.1 q.2) fun q => (w q.1).both) :
    Exploits e (fun a => gap ((law ((w a).oracle.at (k a))).iid (Fin (p a))) ((unif _).iid (Fin (p a))) (D a)) w k := by
  let mix (a : α) (i : ℕ) (coins : Fin (p a) → Str (k a) × Str (m (k a))) (t : Fin (p a)) :=
    if t.val < i then (coins t).2 else (w a).oracle.at (k a) (coins t).1
  have step : Exploits (ext e fun _ => ℕ) (fun q => (unif _).ex fun coins => (w q.1).advantage (k q.1) fun y =>
      D q.1 fun t => if t.val = q.2 then y else mix q.1 q.2 coins t) (fun q => w q.1) fun q => k q.1 := by
    refine .ex (.test _ ?_)
    refine otime_let (fun q => Fin (p q.1.1.1) → Str (m (k q.1.1.1)))
      (fun q t => (w q.1.1.1).oracle.at _ (q.1.2 t).1)
      (fun ⟨⟨⟨a, i⟩, coins⟩, y⟩ real => D a fun t => if t.val = i then y else if t.val < i then (coins t).2 else real t)
      (otime_table ?_ ?_ ?_) ?_ <;> ptime
  refine (hybrid (fun a i => (law (mix a i)).ex fun ys => indicator (D a ys)) step hp fun a i hi => ?_).congr fun a => ?_
  · have redraw (j : ℕ) : ((law (mix a j)).ex fun ys => indicator (D a ys)) =
        (unif _).ex fun coins => (unif _).ex fun c => indicator (D a (mix a j (update coins ⟨i, hi⟩ c))) := by
      rw [ex_law, unif_pi, Law.ex_pi_update _ ⟨i, hi⟩]
    have before (coins c) : mix a i (update coins ⟨i, hi⟩ c) =
        fun t => if t.val = i then (w a).oracle.at (k a) c.1 else mix a i coins t := by
      funext t; simp only [mix, update_apply]; grind
    have after (coins c) : mix a (i + 1) (update coins ⟨i, hi⟩ c) = fun t => if t.val = i then c.2 else mix a i coins t := by
      funext t; simp only [mix, update_apply]; grind
    simp only [redraw, before, after]
    simp only [gap_eq, Law.ex_sub, ex_law, unif_prod, Law.ex_bind, Law.ex_map, Law.ex_const]
  · have first := law_pi_eq_pi fun (_ : Fin (p a)) (c : Str (k a) × Str (m (k a))) => (w a).oracle.at (k a) c.1
    have last := law_pi_eq_pi fun (_ : Fin (p a)) (c : Str (k a) × Str (m (k a))) => c.2
    rw [law_fst] at first
    rw [law_snd fun y => y, law_id] at last
    simp only [gap_eq, mix, Nat.not_lt_zero, Fin.is_lt, ite_true, ite_false, first, last, Law.iid]

variable {X N : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (N a)] [∀ a, DecidableEq (N a)]
  {A : ∀ a, List (Str (k a)) → X a × Bool} (node : ∀ a, X a → N a) (post : ∀ a, Str (m (k a)) → X a → Str (k a))
  (hA : OTime (ext e fun a => List (Str (k a))) (fun q => A q.1 q.2) fun q => (w q.1).both)
  (hpost : OTime (ext (ext e fun a => Str (m (k a))) fun q => X q.1) (fun q => post q.1.1 q.1.2 q.2) fun q => (w q.1.1).both)
  (hN : Bounded e N) (hnode : PTime (ext e X) fun q => node q.1 q.2)
include hk hm hp hA hpost hN hnode

theorem otime_lazily : OTime (ext e fun a => Fin (p a) → Str (m (k a)))
    (fun q => lazily (A q.1) (node q.1) (post q.1) q.2) fun q => (w q.1).both := by
  have step : OTime (ext (ext e fun a => List (N a × Str (m (k a))) × List (Str (k a))) fun q => Str (m (k q.1)))
      (fun q => lazyStep (A q.1.1) (node q.1.1) (post q.1.1) q.1.2 q.2) fun q => (w q.1.1).both := by
    refine otime_let (fun q => X q.1.1 × Bool) (fun ⟨⟨a, state⟩, _⟩ => A a state.2)
      (fun ⟨⟨a, state⟩, fresh⟩ asked => lazyStep (fun _ => asked) (node a) (post a) state fresh) (by ptime) ?_
    refine otime_let (fun q => Str (k q.1.1.1))
      (fun ⟨⟨⟨a, state⟩, fresh⟩, x, _⟩ => post a ((state.1.lookup (node a x)).getD fresh) x)
      (fun ⟨⟨⟨a, state⟩, fresh⟩, asked⟩ y => lazyStep (fun _ => asked) (node a) (fun _ _ => y) state fresh) (by ptime)
      (PTime.oTime ?_)
    simp only [lazyStep]
    ptime
  have lengths (a : α) (l) (s) : (List.foldl (lazyStep (A a) (node a) (post a)) s l).1.length = s.1.length + l.length ∧
      (List.foldl (lazyStep (A a) (node a) (post a)) s l).2.length = s.2.length + l.length := by
    induction l generalizing s with
    | nil => simp
    | cons z l ih => simp only [List.foldl_cons, ih]; simp [lazyStep]; omega
  have all : OTime (ext e fun a => Fin (p a) → Str (m (k a)))
      (fun q => (List.ofFn q.2).foldl (lazyStep (A q.1) (node q.1) (post q.1)) ([], [])) fun q => (w q.1).both := by
    refine otime_foldl (.prod (.length_le hp.weaken.pbound ?_) (.length_le hp.weaken.pbound ?_)) (by simp [lengths])
      ?_ ?_ ?_ <;> ptime
  exact (all.bind (fun q s => A q.1 s.2) (by ptime)).apply fun _ verdict => verdict.2

/-- **A whole table of samples**, of which each query reads one entry. -/
theorem Exploits.table [∀ a, Finite (N a)] :
    Exploits e (fun a => gap ((law ((w a).oracle.at (k a))).iid (N a)) ((unif _).iid (N a)) fun table =>
      interact (A a) (fun x => post a (table (node a x)) x) (p a) []) w k :=
  (samples hk hm hp (fun a zs => lazily (A a) (node a) (post a) zs) (otime_lazily hk hm hp node post hA hpost hN hnode)).congr
    fun a => by simp only [gap, pr_lazily]

end PRFDepth
