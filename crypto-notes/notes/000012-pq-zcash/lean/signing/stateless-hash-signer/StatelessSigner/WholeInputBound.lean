import HashSignerSecurity.QueryRenaming
import StatelessSigner.HonestEvaluations
import StatelessSigner.QuantumForgeryBound
/-! The bound for random functions (Theorem B) for the forgery game on whole inputs: one function H and one function Λ on whole inputs, plain answers, free evaluations uncharged, the final Vf charged. -/
open Finset BigOperators Classical Function
namespace HashSigs.Par
open RandomFunctionGame QuantumForgery
variable {Γ Out Y κ ν β : Type} (π : Par Γ (ν → β) Out Y) (U O M Msg X Wd N : Type)
local notation "K" => κ → β
/-- Bytes of Λ in use under one key: the first and second key words and P; the secrets; R(o, m). -/
abbrev Pos (κ : Type) := (κ ⊕ κ ⊕ κ) ⊕ (π.SecF × ν) ⊕ ((O × M) × κ)
variable (κ) in
/-- The encoding conditions as a structure: inputs are encoded injectively, and an input of Λ shows its class. -/
structure Enc where
  eH : (K × π.AdF × Msg) ⊕ (K × K × Out × M) → X
  eH_inj : Injective eH
  eB : π.Pos O M κ → Wd × N
  eB_inj : Injective eB
  cls : Wd → ℕ
  c0 : ∀ i, cls (eB (.inl i)).1 = 0
  c1 : ∀ i, cls (eB (.inr (.inl i))).1 = 1
  c2 : ∀ i, cls (eB (.inr (.inr i))).1 = 2
/-- Seeds, Λ (key, input, place in the stream), H. -/
abbrev WL (κ β Out : Type) := (U → κ → β) × ((κ → β) → Wd × N → β) × (X → Out)
inductive QL (Ky : Type)
  | key (u : U) | sign (u : U) (o : O) (m : M) | corrupt (u : U) | H (x : X) | L (k : Ky) (w : Wd)
variable (κ) in
inductive AL
  | key (vk : Out) (p : K) | sig (σ : Option (K × K × π.Body)) | seed (s : K) | out (o : Out) | str (f : N → β)
variable {π U O M Msg X Wd N} (e : π.Enc κ O M Msg X Wd N) (mk : List (ν → β) → Msg)
local notation "t" => π.ty U K K K O M K Msg
local notation "Ω" => WL U X Wd N κ β Out
local notation "Q'" => QL U O M X Wd K
local notation "A'" => π.AL κ N
def QL.isEval : Q' → Prop
  | .H _ | .L .. => True
  | _ => False
noncomputable def Enc.H (H : X → Out) (p : K) (T : Addr Γ) (x : List (ν → β)) : Out := H (e.eH (.inl (p, π.code T, mk x)))
def Enc.H8 (H : X → Out) (p r : K) (vk : Out) (m : M) : Out := H (e.eH (.inr (p, r, vk, m)))
def Enc.K1 (ω : Ω) (u : U) : K := fun j => ω.2.1 (ω.1 u) (e.eB (.inl (.inl j)))
def Enc.Krnd (ω : Ω) (u : U) : K := fun j => ω.2.1 (ω.1 u) (e.eB (.inl (.inr (.inl j))))
def Enc.P (ω : Ω) (u : U) : K := fun j => ω.2.1 (ω.1 u) (e.eB (.inl (.inr (.inr j))))
def Enc.S (ω : Ω) (u : U) (s : π.SecF) : ν → β := fun j => ω.2.1 (e.K1 ω u) (e.eB (.inr (.inl (s, j))))
def Enc.R (ω : Ω) (u : U) (x : O × M) : K := fun j => ω.2.1 (e.Krnd ω u) (e.eB (.inr (.inr (x, j))))
variable [Inhabited Γ] [Inhabited β]
noncomputable def Enc.vk (ω : Ω) (u : U) : Out := π.vkOf (e.H mk ω.2.2) (e.P ω u) (π.extS (e.S ω u))
/-- The oracles of the forgery game. -/
noncomputable def Enc.game (ω : Ω) : Q' → A'
  | .key u => .key (e.vk mk ω u) (e.P ω u)
  | .sign u o m => .sig (π.sign (e.H mk ω.2.2) (e.H8 ω.2.2) (e.P ω u) (π.extS (e.S ω u)) (e.R ω u (o, m)) m)
  | .corrupt u => .seed (ω.1 u)
  | .H x => .out (ω.2.2 x)
  | .L k w => .str fun n => ω.2.1 k (w, n)
/-- The winning condition, with the limit Q on signed pairs. -/
def Enc.Wins (Q : ℕ) (ω : Ω) (x : U × M × K × K × π.Body) (η : Hs Q' A') : Prop :=
  π.Vf (e.H mk ω.2.2) (e.H8 ω.2.2) (e.vk mk ω x.1) x.2.1 x.2.2 ∧ ¬ asked η (.corrupt x.1) ∧
    (∀ o, ¬ asked η (.sign x.1 o x.2.1)) ∧ ∀ u, Set.ncard {y : O × M | asked η (.sign u y.1 y.2)} ≤ Q
/-- The history shows that q repeats an evaluation of Vf on an answer of Sign. -/
def Enc.Free (η : Hs Q' A') (q : Q') : Prop :=
  ∃ u o m σ vk p, (.key u, .key vk p) ∈ η ∧ (.sign u o m, .sig (some σ)) ∈ η ∧
    (q = .H (e.eH (.inr (σ.1, σ.2.1, vk, m))) ∨ ∃ x, q = .H x ∧
      ∀ H : X → Out, (∀ y a, (.H y, .out a) ∈ η → H y = a) →
        ∃ v ∈ π.VfT (e.H mk H) (e.H8 H) vk m σ, x = e.eH (.inl (σ.1, π.code v.1, mk v.2)))

def bytes (a : K × K × K) (S : π.SecF → ν → β) (R : O × M → K) : π.Pos O M κ → β :=
  Sum.elim (Sum.elim a.1 (Sum.elim a.2.1 a.2.2)) (Sum.elim (fun i => S i.1 i.2) fun i => R i.1 i.2)
def Enc.typ (ω : Ω) : World t :=
  (ω.1, fun k => (fun j => ω.2.1 k (e.eB (.inl (.inl j))), fun j => ω.2.1 k (e.eB (.inl (.inr (.inl j)))),
      fun j => ω.2.1 k (e.eB (.inl (.inr (.inr j))))),
    fun k s j => ω.2.1 k (e.eB (.inr (.inl (s, j)))), fun k x j => ω.2.1 k (e.eB (.inr (.inr (x, j)))),
    fun x => ω.2.2 (e.eH (.inl x)), fun x => ω.2.2 (e.eH (.inr x)))
noncomputable def Enc.lens : Lens Ω (World t) where
  get := e.typ
  set ω w := (w.seed, fun k => put e.eB (ω.2.1 k) (bytes (w.B11 k) (w.B9 k) (w.B12 k)),
    put e.eH ω.2.2 (Sum.elim w.H w.H8))
  gs ω w := by simp only [Enc.typ, put_at e.eB_inj, put_at e.eH_inj]; rfl
  sg ω w := by
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
    · refine Eq.trans ?_ (put_put e.eB_inj (ω.2.1 k) (bytes (w.B11 k) (w.B9 k) (w.B12 k)))
      show put _ _ _ = _
      congr 1; funext i; rcases i with (_ | _ | _) | _ | _ <;> rfl
    · refine Eq.trans ?_ (put_put e.eH_inj ω.2.2 (Sum.elim w.H w.H8))
      show put _ _ _ = _
      congr 1; funext i; rcases i with _ | _ <;> rfl
noncomputable def Enc.g : Q' → Qry t
  | .key u => .pub u
  | .sign u o m => .sign u o m
  | .corrupt u => .corrupt u
  | .H x => ovr (fun i x => e.eH i = x) (Sum.elim (fun x => .evH x) fun x => .ev8 x) (fun _ => .b11 default) x
  | .L k w => if e.cls w = 0 then .b11 k else if e.cls w = 1 then .b9 k else .b12 k
theorem Enc.g_ev (q : Q') : (e.g (U := U) q).isEval = true ↔ q.isEval := by
  cases q with
  | H x =>
    simp only [Enc.g, ovr, QL.isEval, iff_true]
    split_ifs with h
    · cases h.choose <;> rfl
    · rfl
  | L k w => simp only [Enc.g, QL.isEval, iff_true]; split_ifs <;> rfl
  | _ => simp [Enc.g, Qry.isEval, QL.isEval]
variable [Nonempty Out]
noncomputable def Enc.φ (j : Ω) : Q' → Ans t × Option (K × K × π.Body) → A'
  | .key _, (.pub p w, s) => .key (π.rdO (U := U) (Seed := K) (O := O) (M := M) (Msg := Msg) (.pub p w, s)) p
  | .sign .., a => .sig a.2
  | .corrupt _, (.seed s, _) => .seed s
  | .H x, a => .out (put e.eH j.2.2 (fun _ => π.rdO a) x)
  | .L k w, (.keys a, _) => .str fun n => put e.eB (j.2.1 k) (bytes a default default) (w, n)
  | .L k w, (.secs a, _) => .str fun n => put e.eB (j.2.1 k) (bytes default a default) (w, n)
  | .L k w, (.rs a, _) => .str fun n => put e.eB (j.2.1 k) (bytes default default a) (w, n)
  | _, _ => .sig none
theorem Enc.game_eq (j : Ω) (w : World t) (q : Q') :
    e.game mk (e.lens.set j w) q = e.φ j q (π.realC mk w (e.g q)) := by
  have hw : e.typ (e.lens.set j w) = w := e.lens.gs j w
  cases q with
  | key u =>
    show AL.key (π.vkW mk (e.typ (e.lens.set j w)) u) ((e.typ (e.lens.set j w)).P u) = _
    rw [hw, vk_W]
    simp only [Enc.g, realC, real, Enc.φ, rdO, Abs.view, if_neg (π.absF.top_pub _), Option.getD_some]
  | sign u o m =>
    show AL.sig (π.signW mk (e.typ (e.lens.set j w)) u o m) = _
    rw [hw]; rfl
  | corrupt u => rfl
  | H x =>
    simp only [Enc.game, Enc.φ]; congr 1
    refine put_congr _ ?_
    rintro i rfl
    have : e.g (U := U) (.H (e.eH i)) = _ := put_at e.eH_inj _ _ i
    rw [this]; cases i <;> rfl
  | L k x =>
    have c0 := e.c0; have c1 := e.c1; have c2 := e.c2
    simp only [Enc.game, Enc.g]
    split_ifs with a b <;> simp only [realC, real, Enc.φ] <;> congr 1 <;> funext n <;> refine put_congr _ ?_ <;>
      rintro (i | i | i) h <;> first
        | rfl
        | (have := c0 i; rw [h] at this; simp only at this; omega)
        | (have := c1 i; rw [h] at this; simp only at this; omega)
        | (have := c2 i; rw [h] at this; simp only at this; omega)

theorem Enc.free_val {j : Ω} {w : World t} {η : Hs Q' A'} (c : Cons (e.game mk (e.lens.set j w)) η)
    {u o m σ vk p} (h1 : (.key u, .key vk p) ∈ η) (h2 : (.sign u o m, .sig (some σ)) ∈ η) :
    (e.lens.set j w).2.2 (e.eH (.inr (σ.1, σ.2.1, vk, m))) =
        w.H8 (w.P u, w.R u (o, m), tabW π.absF mk w u π.absF.top, m) ∧
      ∀ v ∈ π.VfT (e.H mk (e.lens.set j w).2.2) (e.H8 (e.lens.set j w).2.2) vk m σ,
        ¬ π.absF.hid (tabW π.absF mk w u) (.inl (π.code v.1)) ∧
        (e.lens.set j w).2.2 (e.eH (.inl (σ.1, π.code v.1, mk v.2))) = tabW π.absF mk w u (π.code v.1) := by
  have hw : e.typ (e.lens.set j w) = w := e.lens.gs j w
  have a : AL.key vk p = AL.key (π.vkW mk (e.typ (e.lens.set j w)) u) _ := c _ h1
  have b : AL.sig (some σ) = AL.sig (π.signW mk (e.typ (e.lens.set j w)) u o m) := c _ h2
  injection a with a; injection b with b
  have eH : e.H mk (e.lens.set j w).2.2 = π.HW mk w := by rw [← hw]; simp only [hw]; exact congrArg (π.HW mk) hw
  have e8 : e.H8 (e.lens.set j w).2.2 = π.H8W w := congrArg π.H8W hw
  rw [hw] at a b
  obtain ⟨bd, hb, rfl⟩ := Option.map_eq_some_iff.1 b.symm
  subst a
  refine ⟨(put_at e.eH_inj _ _ _).trans (by rw [vk_W]; rfl), fun v hv => ?_⟩
  rw [eH, e8] at hv
  obtain ⟨k1, k2, k3⟩ := trace_hon (π.graph.tab_eq _ _) hb v hv
  refine ⟨fun z => k2 ?_, (put_at e.eH_inj _ _ _).trans (k3.trans ?_)⟩
  · rw [π.code_ok k1] at z
    obtain ⟨T, x⟩ := v
    rcases T with ⟨l, α, i, q⟩ | _ | _ | _ | _ | _ <;> try exact z
    refine ⟨?_, z.2⟩
    rw [π.dgt_congr (V := tabW π.absF mk w u ∘ π.code) fun γ => ?_]
    · exact z.1
    · have ok : π.ok (.dg l α γ) := ⟨k1.1, k1.2.1⟩
      rw [comp, π.code_ok ok]; exact π.tab_W mk w u ⟨_, ok⟩
  · rw [π.code_ok k1]; exact π.tab_W mk w u ⟨_, k1⟩

variable [Finite Γ] [Fintype U] [Fintype κ] [Fintype ν] [Fintype β] [Fintype O] [Fintype M]
  [Fintype Msg] [Fintype Out] [Fintype Y] [Fintype X] [Fintype Wd] [Fintype N]
set_option synthInstance.maxSize 4000 in
theorem rand_fn_bound_whole (hf : π.Fit mk) (G : Reg Q' A') (p : Prog G (U × M × K × K × π.Body)) (ψ : G.St)
    (q c Q : ℕ) (hG : ∀ x, (G.pt x).isEval) (hψ : ‖ψ‖ = 1) (hq : nq p q)
    (hc : ncH (fun η y => y.isEval ∧ ¬ e.Free mk η y) p [] c) :
    √(𝔼 ω : Ω, prob (fun _ => e.game mk ω) (e.Wins mk Q ω) p [] ψ) ≤
      2 * q * (√(eps1 U K K O K) + √(π.eps2 U Q)) +
        √((c + π.nVf : ℕ) * (eps1 U K K O K + π.eps2 U Q) + phi Out U K K K) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [e.lens.expect]
  refine expect_le univ_nonempty fun j _ => ?_
  have main := π.rand_fn_bound_quantum mk hf (G.map e.g (e.φ j)) (elim e.g (e.φ j) (π.realC mk) (e.Free mk) p [] []) ψ
    q c Q (fun x => (e.g_ev _).2 (hG x)) hψ (nq_elim _ _ _ _ _ _ _ _ hq)
    (nc_elim _ _ _ _ _ _ _ _ _ (by simpa only [e.g_ev] using hc))
  refine le_trans (ex_le' fun w => ?_) (Real.sqrt_le_iff.1 main).2
  rw [funext (e.game_eq mk j w)]
  refine prob_elim e.g (e.φ j) (π.realC mk) (e.Free mk) (fun y => y.isEval = true) ?_ ?_ w _ _ ?_ p [] [] ψ
    (by simp [Tied]) (by simp [Cons]) (by simp [Cons])
  · rintro η y ⟨u, o, m, σ, vk, p, -, -, rfl | ⟨x, rfl, -⟩⟩ <;> exact (e.g_ev _).2 trivial
  · rintro η y w w' ⟨u, o, m, σ, vk, p, h1, h2, h3⟩ c c' s
    simp only [← e.game_eq mk j] at c c' ⊢
    have s := congrArg Prod.fst (s (.sign u o m) ⟨_, h2⟩ (by simp [Enc.g, Qry.isEval]))
    simp only [Enc.g, realC, real, Ans.sig.injEq] at s
    have f := e.free_val mk c h1 h2
    have f' := e.free_val mk c' h1 h2
    rcases h3 with rfl | ⟨x, rfl, h3⟩
    · exact congrArg AL.out (f.1.trans (s.2.2.2.trans f'.1.symm))
    · obtain ⟨v, a, b⟩ := h3 _ fun y a m => by have := c _ m; injection this with this; exact this.symm
      obtain ⟨v', a', b'⟩ := h3 _ fun y a m => by have := c' _ m; injection this with this; exact this.symm
      have k := e.eH_inj (b.symm.trans b')
      simp only [Sum.inl.injEq, Prod.mk.injEq] at k
      have z := congrFun (congrArg Prod.fst s.2.1) (π.code v.1)
      simp only [Abs.view, if_neg (f.2 v a).1] at z
      rw [k.2.1, if_neg (f'.2 v' a').1] at z
      refine congrArg AL.out ?_
      rw [b, (f.2 v a).2, ← b, b', (f'.2 v' a').2, k.2.1]
      exact Option.some.inj z
  · rintro x η θ T ⟨h1, h2, h3, h4⟩
    have hw : e.typ (e.lens.set j w) = w := e.lens.gs j w
    have inv : ∀ y : Q', ¬ y.isEval → (asked θ (e.g y) ↔ asked η y) := fun y n => by
      rw [T _ (mt (e.g_ev y).1 n)]
      refine ⟨?_, fun a => ⟨y, a, rfl⟩⟩
      rintro ⟨z, a, b⟩
      have nz : ¬ z.isEval := fun k => n ((e.g_ev y).1 (b ▸ (e.g_ev z).2 k))
      cases z <;> cases y <;> simp_all [Enc.g, QL.isEval]
    refine ⟨⟨by rw [← hw]; exact h1, mt (inv (.corrupt _) id).1 h2, fun o => mt (inv (.sign _ o _) id).1 (h3 o)⟩,
      fun u => ?_⟩
    exact le_of_eq_of_le (congrArg Set.ncard (Set.ext fun y => inv (.sign u y.1 y.2) id)) (h4 u)
end HashSigs.Par
