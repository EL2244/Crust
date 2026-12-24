import StatelessSigner.WholeInputParameters
import StatelessSigner.WindowDensity
import StatelessSigner.SchemeInterface
import StatelessSigner.VerifierDecisionTree
/-! The game of Theorem B has its usual powers. Signing succeeds, and forgers that use Sign, Corrupt, evaluations,
free evaluations and superposition get what they should from them. -/
open Finset BigOperators Classical Function
namespace HashSigs
namespace QuantumForgery
variable {Q A O : Type} {R : Reg Q A}
/-- Ask a list of classical queries, then output. -/
def asks (out : Hs Q A → O) : List Q → Hs Q A → Prog R O
  | [], θ => .done (out θ)
  | q :: l, θ => .ask q fun a => asks out l ((q, a) :: θ)
def after (F : Q → A) (l : List Q) (θ : Hs Q A) : Hs Q A := (l.map fun q => (q, F q)).reverse ++ θ
theorem prob_asks (out : Hs Q A → O) (F : Q → A) (E) (l θ) (ψ : R.St) :
    prob (fun _ => F) E (asks out l θ) θ ψ = ind (E (out (after F l θ)) (after F l θ)) * ‖ψ‖ ^ 2 := by
  induction l generalizing θ with
  | nil => rfl
  | cons q l ih => simpa [prob, tot, asks, after] using ih ((q, F q) :: θ)
theorem nq_asks (out : Hs Q A → O) (l θ) : nq (asks (R := R) out l θ) 0 := by
  induction l generalizing θ with
  | nil => trivial
  | cons q l ih => exact fun a => ih _
theorem ncH_asks (out : Hs Q A → O) {ev : Hs Q A → Q → Prop} {e : Q → Bool} (h : ∀ θ q, ev θ q → e q) (l θ c)
    (hc : l.countP e ≤ c) : ncH ev (asks (R := R) out l θ) θ c := by
  induction l generalizing θ c with
  | nil => trivial
  | cons q l ih =>
    rw [List.countP_cons] at hc
    by_cases k : ev θ q
    · simp only [h _ _ k, if_true] at hc
      exact ⟨c - 1, by rw [if_pos k]; omega, fun a => ih _ _ (by omega)⟩
    · exact ⟨c, by rw [if_neg k]; rfl, fun a => ih _ _ (by omega)⟩
theorem mem_after {F : Q → A} {l q a} : (q, a) ∈ after F l [] ↔ q ∈ l ∧ a = F q := by
  simp only [after, List.append_nil, List.mem_reverse, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, x, y, z⟩ => ⟨y ▸ x, y ▸ z.symm⟩, fun h => ⟨q, h.1, rfl, h.2.symm⟩⟩
theorem asked_after {F : Q → A} {l q} : asked (after F l []) q ↔ q ∈ l := by simp [asked, mem_after]

/-- Half the sum (s = 1) or half the difference (s = -1) of the two values of the query register. -/
noncomputable def half (s : ℂ) : EuclideanSpace ℂ (Bool × Bool) →ₗ[ℂ] EuclideanSpace ℂ (Bool × Bool) where
  toFun φ := WithLp.toLp 2 fun i => (φ i + s * φ (!i.1, i.2)) / 2
  map_add' a b := by ext i; simp; ring
  map_smul' c a := by ext i; simp; ring
theorem half_norm (φ) : ‖half 1 φ‖ ^ 2 + ‖half (-1) φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool, half, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.sq_norm, Complex.normSq_apply]
  simp
  ring
/-- Deutsch's algorithm: one query in superposition gives the parity of two bits. -/
theorem deutsch (pt : Bool → Q) (bit : A → Bool) : ∃ (G : Reg Q A) (p : Prog G Bool) (ψ : G.St),
    (∀ x, ∃ b, G.pt x = pt b) ∧ ‖ψ‖ = 1 ∧ nq p 1 ∧ (∀ ev, ncH ev p [] 0) ∧
    ∀ F, prob (fun _ => F) (fun o _ => o = xor (bit (F (pt false))) (bit (F (pt true)))) p [] ψ = 1 := by
  let G : Reg Q A := ⟨Bool, Bool, pt, fun _ a => if bit a then Equiv.boolNot else 1⟩
  let ψ : EuclideanSpace ℂ (Bool × Bool) := WithLp.toLp 2 fun i => if i.2 then -1 / 2 else 1 / 2
  refine ⟨G, .qry (.meas 2 ![half 1, half (-1)] (fun φ => ?_) fun i => .done (i = 1)), ψ, fun x => ⟨x, rfl⟩, ?_,
    ⟨0, rfl, fun _ => trivial⟩, fun _ _ => trivial, fun F => ?_⟩
  · rw [Fin.sum_univ_two]; exact (half_norm φ).le
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    simp [ψ, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; norm_num
  · simp only [prob, tot, mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, Fin.sum_univ_two]
    show ind _ * ‖half 1 (orc (R := G) F ψ)‖ ^ 2 + ind _ * ‖half (-1) (orc (R := G) F ψ)‖ ^ 2 = 1
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool, half, LinearMap.coe_mk, AddHom.coe_mk,
      orc, G, ψ]
    cases a : bit (F (pt false)) <;> cases b : bit (F (pt true)) <;> simp [ind, a, b] <;> norm_num
end QuantumForgery

namespace Par
open QuantumForgery
variable {Γ Out κ ν β U O M Msg X Wd N : Type} {π : Par Γ (ν → β) Out (ν → β)}
theorem tab_off {h h' : Addr Γ → List (ν → β) → Out} (e : ∀ T x, π.ok T → ¬ isdg T → h' T x = h T x) (S T)
    (a : π.ok T) (b : ¬ isdg T) : π.graph.tab h' S T = π.graph.tab h S T := by
  induction' hr : π.graph.rank T using Nat.strong_induction_on with r ih generalizing T
  rw [Graph.tab_eq, Graph.tab_eq _ h, e _ _ a b]; congr 1
  apply Graph.msg_congr
  rintro (c | c) hc
  · exact congrArg π.tr (ih _ (hr ▸ π.graph.rank_lt _ _ hc) c (π.ok_kids a hc) (π.kid_facts a hc).2.1 rfl)
  · rfl
variable (e : π.Enc κ O M Msg X Wd N) (mk : List (ν → β) → Msg) [Inhabited Γ] [Inhabited β]
local notation "K" => κ → β
local notation "Ω" => WL U X Wd N κ β Out
/-- The answer of Sign. -/
noncomputable def Enc.sg (ω : Ω) (u : U) (o : O) (m : M) : Option (K × K × π.Body) :=
  π.sign (e.H mk ω.2.2) (e.H8 ω.2.2) (e.P ω u) (π.extS (e.S ω u)) (e.R ω u (o, m)) m
noncomputable def Enc.V (ω : Ω) (u : U) := π.graph.tab (e.H mk ω.2.2 (e.P ω u)) (π.extS (e.S ω u))
noncomputable def Enc.ots (ω : Ω) (u : U) (o : O) (m : M) (l : ℕ) : ℕ :=
  π.al (π.idx (e.H8 ω.2.2 (e.P ω u) (e.R ω u (o, m)) (e.vk mk ω u) m)) (l + 1)
/-- The inputs of the search for a counter in layer l. -/
noncomputable def Enc.tries (ω : Ω) (u : U) (o : O) (m : M) (l : ℕ) (γ : Γ) : X :=
  e.eH (.inl (e.P ω u, π.code (.dg l (e.ots mk ω u o m l) γ),
    mk [π.tr (e.V mk ω u (π.root (l + 1) (e.ots mk ω u o m l)))]))
variable (u : U) (o : O) (m : M) (l : Fin π.L)
theorem Enc.ots_ok (ω : Ω) (γ) : π.ok (.dg l (e.ots mk ω u o m l) γ) := ⟨l.2, al_lt (π.idx_lt _) l.2⟩
theorem Enc.tries_inj (ω : Ω) : Injective (e.tries mk ω u o m l) := fun a b h => by
  have := e.eH_inj h
  simp only [π.code_ok (e.ots_ok mk u o m l ω _)] at this
  simpa using this
theorem Enc.tries_put (ω : Ω) (f) :
    e.tries mk (ω.1, ω.2.1, put (e.tries mk ω u o m l) ω.2.2 f) u o m l = e.tries mk ω u o m l := by
  have h : ∀ T x, π.ok T → ¬ isdg T → e.H mk (put (e.tries mk ω u o m l) ω.2.2 f) (e.P ω u) T x =
      e.H mk ω.2.2 (e.P ω u) T x := fun T x a b => ovr_off fun γ k => by
    have := e.eH_inj k
    simp only [π.code_ok (e.ots_ok mk u o m l ω _), π.code_ok a, Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq] at this
    exact b ⟨_, _, _, this.2.1.symm⟩
  have v : e.vk mk (ω.1, ω.2.1, put (e.tries mk ω u o m l) ω.2.2 f) u = e.vk mk ω u :=
    tab_off h _ _ π.ok_top (by simp [isdg, top])
  have a : e.ots mk (ω.1, ω.2.1, put (e.tries mk ω u o m l) ω.2.2 f) u o m l = e.ots mk ω u o m l := by
    unfold Enc.ots; rw [v]
    exact congrArg (fun D => π.al (π.idx D) _) (ovr_off fun γ k => by cases e.eH_inj k)
  have k : Sum.inl (π.root (l + 1) (e.ots mk ω u o m l)) ∈ π.kids (.dg l (e.ots mk ω u o m l) default) := .head _
  funext γ
  rw [Enc.tries, a]
  exact congrArg (fun y => e.eH (.inl (_, _, mk [π.tr y]))) (tab_off h _ _
    (π.ok_kids (e.ots_ok mk u o m l ω _) k) (π.kid_facts (e.ots_ok mk u o m l ω _) k).2.1)
noncomputable def Enc.triesLens : Lens Ω (Γ → Out) where
  get ω γ := ω.2.2 (e.tries mk ω u o m l γ)
  set ω f := (ω.1, ω.2.1, put (e.tries mk ω u o m l) ω.2.2 f)
  gs ω f := by
    funext γ; rw [e.tries_put mk]; exact put_at (e.tries_inj mk u o m l ω) _ _ _
  sg ω f := by
    simp only [e.tries_put mk, put_put (e.tries_inj mk u o m l ω)]
variable [Fintype Γ] [Fintype U] [Fintype κ] [Fintype β] [Fintype Out] [Fintype X] [Fintype Wd] [Fintype N] [Nonempty Out]
theorem pr_all {A : Out → Prop} (s : List Γ) (hs : s.Nodup) :
    pr (fun f : Γ → Out => ∀ γ ∈ s, ¬ A (f γ)) = (1 - pr A) ^ s.length := by
  have a : ∀ f : Γ → Out, (if ∀ γ ∈ s, ¬ A (f γ) then (1 : ℝ) else 0) =
      ∏ γ, if γ ∈ s then 1 - (if A (f γ) then 1 else 0) else 1 := fun f => by
    split_ifs with h
    · exact (prod_eq_one fun γ _ => by split_ifs with a b <;> simp_all).symm
    · simp only [not_forall, not_not] at h
      obtain ⟨γ, a, b⟩ := h
      exact (prod_eq_zero (mem_univ γ) (by simp [a, b])).symm
  unfold pr
  rw [expect_congr rfl fun f _ => (by convert a f), ex_pi fun γ y => if γ ∈ s then 1 - (if A y then (1 : ℝ) else 0) else 1,
    ← List.toFinset_card_of_nodup hs, ← prod_const, ← prod_subset (subset_univ s.toFinset)]
  · exact prod_congr rfl fun γ h => by
      simp only [List.mem_toFinset.1 h, if_true, expect_sub_distrib, Fintype.expect_const]
  · intro γ _ h
    simp only [mt List.mem_toFinset.2 h, if_false, Fintype.expect_const]
omit l in
/-- Sign fails only if a search does. -/
theorem Enc.sign_fails (hs : π.search.Nodup) : pr (fun ω : Ω => e.sg mk ω u o m = none) ≤
    π.L * (1 - pr fun y => π.win (π.dig y) = true) ^ π.search.length := by
  refine (pr_mono (F := fun ω => ∃ l : Fin π.L, ∀ γ ∈ π.search,
    ¬ π.win (π.dig ((e.triesLens mk u o m l).get ω γ)) = true) fun ω h => ?_).trans ((pr_exists _).trans (le_of_eq ?_))
  · rw [Enc.sg, sign, Option.map_eq_none_iff, signT] at h
    split_ifs at h with g
    obtain ⟨l, g⟩ := not_forall.1 g
    refine ⟨l, fun γ k z => g (List.find?_isSome.2 ⟨γ, k, ?_⟩)⟩
    rw [Graph.tab_eq]
    exact z
  · rw [← pr_all _ hs]
    refine (sum_congr rfl fun l _ => (e.triesLens mk u o m l).expect_get
      fun f => ind (∀ γ ∈ π.search, ¬ π.win (π.dig (f γ)) = true)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

local notation "Q'" => QL U O M X Wd K
def QL.ev {U O M X Wd Ky : Type} : QL U O M X Wd Ky → Bool
  | .H _ | .L .. => true
  | _ => false
theorem QL.ev_of {U O M X Wd κ β : Type} {q : QL U O M X Wd (κ → β)} (h : q.isEval) : q.ev := by
  cases q <;> first | rfl | cases h
local notation "A'" => π.AL κ N
variable {G : Reg (QL U O M X Wd (κ → β)) (π.AL κ N)} {ψ : G.St} (hψ : ‖ψ‖ = 1)
omit l
include hψ
theorem chance_ge {T : Type} {p : Prog G T} {E : Ω → T → Hs Q' A' → Prop}
    (h : ∀ ω, e.sg mk ω u o m ≠ none → prob (fun _ => e.game mk ω) (E ω) p [] ψ = ‖ψ‖ ^ 2) :
    1 - pr (fun ω : Ω => e.sg mk ω u o m = none) ≤ 𝔼 ω, prob (fun _ => e.game mk ω) (E ω) p [] ψ := by
  rw [pr, ← Fintype.expect_const (ι := Ω) (1 : ℝ), ← expect_sub_distrib]
  refine expect_le_expect fun ω _ => ?_
  split_ifs with k
  · simpa using prob_nonneg _ _ _ _
  · simp [h ω k, hψ]
/-- If all digests select the same leaves, a signature and no evaluation make a forgery. The forger may first ask
for any other signatures l, within the limit. -/
theorem Enc.replay_wins (h : ∀ D D', π.idx D = π.idx D' ∧ π.lf D = π.lf D') {m' : M} (hm : m ≠ m')
    (l : List (O × M)) (hl : ∀ x ∈ l, x.2 ≠ m') :
    ∃ p : Prog G (U × M × K × K × π.Body), nq p 0 ∧ ncH (fun η y => y.isEval ∧ ¬ e.Free mk η y) p [] 0 ∧
      1 - pr (fun ω : Ω => e.sg mk ω u o m = none) ≤ 𝔼 ω, prob (fun _ => e.game mk ω) (e.Wins mk (l.length + 1) ω) p [] ψ ∧
      ∀ ω : Ω, prob (fun _ => e.game mk ω) (fun _ θ => ∀ x ∈ l, asked θ (.sign u x.1 x.2)) p [] ψ = 1 := by
  refine ⟨asks (fun θ => (u, m', match θ with
      | (_, .sig (some σ)) :: _ => σ
      | _ => (default, default, ⟨default, default, default, default, default⟩)))
      (l.map (fun x => .sign u x.1 x.2) ++ [.sign u o m]) [], nq_asks ..,
    ncH_asks _ (fun _ _ k => QL.ev_of k.1) _ _ _ (by simp [QL.ev]), chance_ge e mk u o m hψ fun ω k => ?_, fun ω => ?_⟩
  swap
  · rw [prob_asks, ind_pos fun x k => asked_after.2 (List.mem_append_left _ (List.mem_map_of_mem k))]; simp [hψ]
  obtain ⟨σ, k⟩ := Option.ne_none_iff_exists'.1 k
  rw [prob_asks, ind_pos, one_mul]
  refine ⟨?_, by simp [asked_after], fun o' k => ?_, fun v => ?_⟩
  · have a := sign_ok _ _ _ _ _ _ _ k
    have b : after (e.game mk ω) (l.map (fun x => .sign u x.1 x.2) ++ [.sign u o m]) [] = (.sign u o m, .sig (some σ)) ::
        after (e.game mk ω) (l.map fun x => .sign u x.1 x.2) [] := by rw [← k]; simp [after]; rfl
    simp only [b, Vf, vfD, froots, fleafO] at a ⊢
    rw [(h _ _).1, (h _ _).2]; exact a
  · simp only [asked_after, List.mem_append, List.mem_map, List.mem_singleton, QL.sign.injEq] at k
    exact k.elim (fun ⟨x, a, b⟩ => hl x a b.2.2) fun k => hm k.2.2.symm
  · refine (Set.ncard_le_ncard (t := ((o, m) :: l).toFinset) (fun x k => ?_) (Set.toFinite _)).trans
      ((Set.ncard_coe_finset _).trans_le (List.toFinset_card_le _))
    simp only [Set.mem_setOf_eq, asked_after, List.mem_append, List.mem_map, List.mem_singleton, QL.sign.injEq] at k
    simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_cons]
    exact k.elim (fun ⟨y, a, b⟩ => .inr ((Prod.ext b.2.1 b.2.2 : y = x) ▸ a)) fun k => .inl (Prod.ext k.2.1 k.2.2)
omit hψ
/-- The same parameters, with a digest that always selects the same leaves. -/
def blind (π : Par Γ (ν → β) Out (ν → β)) : Par Γ (ν → β) Out (ν → β) :=
  { π with idx _ := 0, lf _ _ := 0, idx_lt _ := Nat.two_pow_pos _, lf_lt _ _ := Nat.two_pow_pos _ }
def Enc.blind : π.blind.Enc κ O M Msg X Wd N := { e with }
include u o in
theorem Enc.blind_falls (hs : π.search.Nodup) {m' : M} (hm : m ≠ m') (l : List (O × M)) (hl : ∀ x ∈ l, x.2 ≠ m')
    {G : Reg Q' (π.blind.AL κ N)} {ψ : G.St} (hψ : ‖ψ‖ = 1) :
    ∃ p : Prog G _, nq p 0 ∧ ncH (fun η y => y.isEval ∧ ¬ e.blind.Free mk η y) p [] 0 ∧
      1 - π.L * (1 - pr fun y => π.win (π.dig y) = true) ^ π.search.length ≤
        𝔼 ω : Ω, prob (fun _ => e.blind.game mk ω) (e.blind.Wins mk (l.length + 1) ω) p [] ψ ∧
      ∀ ω : Ω, prob (fun _ => e.blind.game mk ω) (fun _ θ => ∀ x ∈ l, asked θ (.sign u x.1 x.2)) p [] ψ = 1 :=
  (e.blind.replay_wins mk u o m hψ (fun _ _ => ⟨rfl, rfl⟩) hm l hl).imp fun _ h =>
    ⟨h.1, h.2.1, le_trans (sub_le_sub_left (e.blind.sign_fails mk u o m hs) _) h.2.2.1, h.2.2.2⟩
include hψ
/-- With the public key and all values of H, a forger needs no signature. -/
theorem Enc.tables_win : ∃ p : Prog G (U × M × K × K × π.Body), nq p 0 ∧
    ncH (fun η y => y.isEval ∧ ¬ e.Free mk η y) p [] (Fintype.card X) ∧
      1 - pr (fun ω : Ω => e.sg mk ω u o m = none) ≤ 𝔼 ω, prob (fun _ => e.game mk ω) (e.Wins mk 0 ω) p [] ψ := by
  have : Nonempty π.Body := ⟨⟨default, default, default, default, default⟩⟩
  refine ⟨asks (fun θ => (u, m, Classical.epsilon fun σ => ∀ H vk p, (QL.key u, AL.key vk p) ∈ θ →
      (∀ x, (QL.H x, AL.out (H x)) ∈ θ) → π.Vf (e.H mk H) (e.H8 H) vk m σ)) (.key u :: univ.toList.map .H) [],
    nq_asks .., ncH_asks _ (fun _ _ k => QL.ev_of k.1) _ _ _ ?_, chance_ge e mk u o m hψ fun ω k => ?_⟩
  · rw [List.countP_cons_of_neg (by simp [QL.ev])]
    exact List.countP_le_length.trans (by simp)
  obtain ⟨σ, k⟩ := Option.ne_none_iff_exists'.1 k
  rw [prob_asks, ind_pos, one_mul]
  refine ⟨?_, by simp [asked_after], by simp [asked_after], fun v => (congrArg Set.ncard
    (Set.eq_empty_iff_forall_notMem.2 fun y k => by simpa using asked_after.1 k)).trans_le (by simp)⟩
  refine Classical.epsilon_spec (p := fun σ => ∀ H vk p, 
    (QL.key u, AL.key vk p) ∈ after (e.game mk ω) (.key u :: univ.toList.map .H) [] →
    (∀ x, (QL.H x, AL.out (H x)) ∈ after (e.game mk ω) (.key u :: univ.toList.map .H) []) → π.Vf (e.H mk H) (e.H8 H) vk m σ) ⟨σ, fun H vk p a b => ?_⟩ _ _ _
    (mem_after.2 ⟨.head _, rfl⟩) fun x => mem_after.2 ⟨by simp, rfl⟩
  obtain rfl : H = ω.2.2 := funext fun x => AL.out.inj (mem_after.1 (b x)).2
  rw [(AL.key.inj (mem_after.1 a).2).1]
  exact sign_ok _ _ _ _ _ _ _ k
/-- After Corrupt, one evaluation of Λ gives the key from which all secrets of u are cut. -/
theorem Enc.corrupt_opens (h : ∀ i j, (e.eB (.inl (.inl i))).1 = (e.eB (.inl (.inl j))).1) (i : κ) :
    ∃ p : Prog G K, nq p 0 ∧ ncH (fun η y => y.isEval ∧ ¬ e.Free mk η y) p [] 1 ∧
      ∀ ω : Ω, prob (fun _ => e.game mk ω) (fun k _ => k = e.K1 ω u) p [] ψ = 1 := by
  refine ⟨.ask (.corrupt u) fun a => asks (fun θ => match θ with
      | (_, .str f) :: _ => fun j => f (e.eB (.inl (.inl j))).2
      | _ => default) [.L (match a with | .seed s => s | _ => default) (e.eB (.inl (.inl i))).1] [(.corrupt u, a)],
    fun _ => nq_asks .., ⟨1, by simp [QL.isEval], fun _ => ncH_asks _ (fun _ _ k => QL.ev_of k.1) _ _ _ List.countP_le_length⟩,
    fun ω => ?_⟩
  simp only [prob, tot, asks, Enc.game, Pi.zero_apply, zero_mul, zero_add, hψ]
  rw [ind_pos]; · simp
  funext j; rw [h i j]; rfl
omit hψ
/-- Follow a decision tree of evaluations of H. -/
noncomputable def follow (p : K) : Tree (Addr Γ × List (ν → β)) Out Unit → Prog G Unit
  | .ret _ => .done ()
  | .ask x k => .ask (.H (e.eH (.inl (p, π.code x.1, mk x.2)))) fun
    | .out y => follow p (k y)
    | _ => .done ()
theorem follow_nq (p t) : nq (follow (G := G) e mk p t) 0 := by
  induction t with
  | ret => trivial
  | ask x k ih => rw [follow]; rintro (_ | _ | _ | _ | _) <;> first | trivial | exact ih _
theorem follow_free {vk p σ} (t η) (a : (QL.key u, AL.key vk p) ∈ η) (b : (QL.sign u o m, AL.sig (some σ)) ∈ η)
    (h : ∀ H : X → Out, (∀ y a, (QL.H y, AL.out a) ∈ η → H y = a) →
      ∀ v ∈ t.tr fun x => e.H mk H σ.1 x.1 x.2, v ∈ π.VfT (e.H mk H) (e.H8 H) vk m σ) :
    ncH (fun η y => y.isEval ∧ ¬ e.Free mk η y) (follow (G := G) e mk σ.1 t) η 0 := by
  induction t generalizing η with
  | ret => trivial
  | ask x k ih =>
    rw [follow]
    refine ⟨0, by rw [if_neg fun z => z.2 ⟨u, o, m, σ, vk, p, a, b, .inr ⟨_, rfl, fun H c => ⟨x, h H c x (.head _), rfl⟩⟩⟩], ?_⟩
    rintro (_ | _ | _ | y | _) <;> try trivial
    refine ih y _ (.tail _ a) (.tail _ b) fun H c v z => h H (fun y a m => c y a (.tail _ m)) v (.tail _ ?_)
    have : e.H mk H σ.1 x.1 x.2 = y := c _ _ (.head _)
    subst this; exact z
theorem follow_asks (ω : Ω) (p t η) (E : Q' → Prop) (h : ∀ q, E q → asked η q ∨
    ∃ v ∈ t.tr fun x => e.H mk ω.2.2 p x.1 x.2, q = .H (e.eH (.inl (p, π.code v.1, mk v.2)))) :
    prob (fun _ => e.game mk ω) (fun _ θ => ∀ q, E q → asked θ q) (follow (G := G) e mk p t) η ψ = ‖ψ‖ ^ 2 := by
  induction t generalizing η with
  | ret => simp only [follow, prob, tot]; rw [ind_pos fun q k => (h q k).resolve_right (by simp [Tree.tr]), one_mul]
  | ask x k ih =>
    simp only [follow, prob, tot, Enc.game, Pi.zero_apply, zero_mul, zero_add]
    refine ih _ _ fun q z => ?_
    rcases h q z with a | ⟨v, a | ⟨_, a⟩, rfl⟩
    exacts [.inl ((asked_cons ..).2 (.inr a)), .inl ((asked_cons ..).2 (.inl rfl)), .inr ⟨v, a, rfl⟩]
include hψ
/-- Checking an answer of Sign costs nothing: a program makes all of the verifier's evaluations with c = 0. -/
theorem Enc.verify_free : ∃ p : Prog G Unit, nq p 0 ∧ ncH (fun η y => y.isEval ∧ ¬ e.Free mk η y) p [] 0 ∧
    ∀ (ω : Ω) σ, e.sg mk ω u o m = some σ → prob (fun _ => e.game mk ω) (fun _ θ => ∀ q,
      (∃ v ∈ π.VfT (e.H mk ω.2.2) (e.H8 ω.2.2) (e.vk mk ω u) m σ, q = .H (e.eH (.inl (σ.1, π.code v.1, mk v.2)))) →
        asked θ q) p [] ψ = 1 := by
  choose t ht using fun (σ : K × K × π.Body) D => π.cmp_trace σ.2.2.raw D
  refine ⟨.ask (.key u) fun
    | .key vk _ => .ask (.sign u o m) fun
      | .sig (some σ) => .ask (.H (e.eH (.inr (σ.1, σ.2.1, vk, m)))) fun
        | .out D => follow e mk σ.1 (t σ D)
        | _ => .done ()
      | _ => .done ()
    | _ => .done (), ?_, ⟨0, by simp [QL.isEval], ?_⟩, fun ω σ k => ?_⟩
  · rintro (_ | _ | _ | _ | _) <;> try trivial
    rintro (_ | _ | _ | _ | _) <;> try trivial
    rename_i s; cases s; trivial
    rintro (_ | _ | _ | _ | _) <;> first | trivial | exact follow_nq ..
  · rintro (⟨vk, p⟩ | _ | _ | _ | _) <;> try trivial
    refine ⟨0, by simp [QL.isEval], ?_⟩
    rintro (_ | (_ | σ) | _ | _ | _) <;> try trivial
    refine ⟨0, by rw [if_neg fun z => z.2 ⟨u, o, m, σ, vk, p, .tail _ (.head _), .head _, .inl rfl⟩], ?_⟩
    rintro (_ | _ | _ | D | _) <;> try trivial
    refine follow_free e mk u o m _ _ (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) fun H c v z => ?_
    rw [(ht σ D _).1] at z
    rw [VfT, show e.H8 H σ.1 σ.2.1 vk m = D from c _ _ (.head _)]; exact z
  · have k : π.sign _ _ _ _ _ _ = _ := k
    simp only [prob, tot, Enc.game, k, Pi.zero_apply, zero_mul, zero_add]
    refine (follow_asks e mk ω _ _ _ _ fun q z => .inr ?_).trans (by simp [hψ])
    rw [(ht σ _ _).1]; exact z
end Par

namespace ConcreteParams
open Par QuantumForgery
theorem upto_spec {n} (h : n ≤ 2 ^ 64) : (upto n).Nodup ∧ (upto n).length = n := by
  rw [upto_def]
  refine ⟨(List.nodup_map_iff_inj_on List.nodup_range).2 fun a x b y e => ?_, by simp⟩
  have := congrArg Fin.val e
  rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ((List.mem_range.1 x).trans_le h),
    Nat.mod_eq_of_lt ((List.mem_range.1 y).trans_le h)] at this
theorem par_search : par.search = upto (2 ^ 24) := rfl
theorem search_nodup : par.search.Nodup := par_search ▸ (upto_spec (by norm_num)).1
theorem searches_fail : par.L * (1 - pr fun y => par.win (par.dig y) = true) ^ par.search.length ≤
    12 * (2 : ℝ) ^ (-17000 : ℝ) := by
  have a : par.win = win := by simp only [par]
  have b := Bal.of_equiv (Fin.appendEquiv (α := Fin 256) 16 16).symm fun y => ind (win y = true)
  have c := no_counter
  rw [par_search, (upto_spec (by norm_num)).2, a, show par.L = 12 from rfl, show par.dig = first from rfl]
  generalize win = w at b c
  generalize (2 ^ 24 : ℕ) = n at c
  have : pr (fun y : By 32 => w (first y) = true) = pr fun y => w y = true := b
  rw [this]
  exact mul_le_mul_of_nonneg_left c (by norm_num)
variable (id : By 32) (path : Word) {U : Type} [Fintype U] (u : U) (o : Word) (m : By 32)
local notation "Ω" => WL U (By 32 × Wds 121) (Wds 8) (Fin 4096) (Fin 32) (Fin 256) (By 32)
local notation "Q'" => QL U Word (By 32) (By 32 × Wds 121) (Wds 8) (By 32)
/-- At our parameters, Sign fails with chance at most 12 · 2^-17000. -/
theorem sign_succeeds : pr (fun ω : Ω => (encB id path).sg mk ω u o m = none) ≤ 12 * (2 : ℝ) ^ (-17000 : ℝ) :=
  (pr_le' fun _ h => h).trans (((encB id path).sign_fails mk u o m search_nodup).trans searches_fail)
/-- With a digest that always selects the same leaves, a signature makes a forgery, after any others within the limit. -/
theorem blind_falls {G : Reg Q' (par.blind.AL (Fin 32) (Fin 4096))} {ψ : G.St} (hψ : ‖ψ‖ = 1) {m'} (hm : m ≠ m')
    (l : List (Word × By 32)) (hl : ∀ x ∈ l, x.2 ≠ m') : let e := (encB id path).blind
    ∃ p : Prog G _, nq p 0 ∧ ncH (fun η y => y.isEval ∧ ¬ e.Free mk η y) p [] 0 ∧
      1 - 12 * (2 : ℝ) ^ (-17000 : ℝ) ≤ 𝔼 ω : Ω, prob (fun _ => e.game mk ω) (e.Wins mk (l.length + 1) ω) p [] ψ ∧
      ∀ ω : Ω, prob (fun _ => e.game mk ω) (fun _ θ => ∀ x ∈ l, asked θ (.sign u x.1 x.2)) p [] ψ = 1 :=
  ((encB id path).blind_falls mk u 0 m search_nodup hm l hl hψ).imp fun _ h => ⟨h.1, h.2.1,
    le_trans (sub_le_sub_left searches_fail _) (h.2.2.1.trans (ex_le' fun _ => le_rfl)), h.2.2.2⟩
variable {G : Reg (QL U Word (By 32) (By 32 × Wds 121) (Wds 8) (By 32)) (par.AL (Fin 32) (Fin 4096))} {ψ : G.St}
  (hψ : ‖ψ‖ = 1)
include hψ
include u in
/-- A forger that evaluates H everywhere wins with no signature. -/
theorem tables_win : ∃ p : Prog G _, nq p 0 ∧
    ncH (fun η y => y.isEval ∧ ¬ (encB id path).Free mk η y) p [] (Fintype.card (By 32 × Wds 121)) ∧
      1 - 12 * (2 : ℝ) ^ (-17000 : ℝ) ≤
        𝔼 ω : Ω, prob (fun _ => (encB id path).game mk ω) ((encB id path).Wins mk 0 ω) p [] ψ :=
  ((encB id path).tables_win mk u 0 default hψ).imp fun _ h =>
    ⟨h.1, h.2.1, le_trans (sub_le_sub_left
      (((encB id path).sign_fails mk u 0 default search_nodup).trans searches_fail) _) (h.2.2.trans (ex_le' fun _ => le_rfl))⟩
theorem corrupt_opens : ∃ p : Prog G (By 32), nq p 0 ∧ ncH (fun η y => y.isEval ∧ ¬ (encB id path).Free mk η y) p [] 1 ∧
    ∀ ω : Ω, prob (fun _ => (encB id path).game mk ω) (fun k _ => k = (encB id path).K1 ω u) p [] ψ = 1 :=
  (encB id path).corrupt_opens mk u hψ (fun _ _ => rfl) 0
theorem verify_free : let e := encB id path
    ∃ p : Prog G Unit, nq p 0 ∧ ncH (fun η y => y.isEval ∧ ¬ e.Free mk η y) p [] 0 ∧
    ∀ (ω : Ω) σ, e.sg mk ω u o m = some σ → prob (fun _ => e.game mk ω) (fun _ θ => ∀ q,
      (∃ v ∈ par.VfT (e.H mk ω.2.2) (e.H8 ω.2.2) (e.vk mk ω u) m σ, q = .H (e.eH (.inl (σ.1, par.code v.1, mk v.2)))) →
        asked θ q) p [] ψ = 1 := (encB id path).verify_free mk u o m hψ
omit hψ
/-- One quantum query gives the parity of a bit of H at two inputs. -/
theorem superposition (x : Bool → By 32 × Wds 121) (bit : By 32 → Bool) :
    ∃ (G : Reg Q' (par.AL (Fin 32) (Fin 4096))) (p : Prog G Bool) (ψ : G.St), (∀ x, (G.pt x).isEval) ∧ ‖ψ‖ = 1 ∧ nq p 1 ∧
      ncH (fun η y => y.isEval ∧ ¬ (encB id path).Free mk η y) p [] 0 ∧ ∀ ω : Ω, prob (fun _ => (encB id path).game mk ω)
        (fun b _ => b = xor (bit (ω.2.2 (x false))) (bit (ω.2.2 (x true)))) p [] ψ = 1 := by
  obtain ⟨G, p, ψ, a, b, c, d, f⟩ := deutsch (Q := Q') (A := par.AL (Fin 32) (Fin 4096)) (fun b => .H (x b))
    fun | .out y => bit y | _ => false
  exact ⟨G, p, ψ, fun x => by obtain ⟨_, k⟩ := a x; rw [k]; trivial, b, c, d _, fun ω => f _⟩
end ConcreteParams
end HashSigs
