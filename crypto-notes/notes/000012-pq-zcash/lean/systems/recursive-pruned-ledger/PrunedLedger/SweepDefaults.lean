import PrunedLedger.PlanOrdering
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {Q : Kem} {O : Order} {J : Job} {ch : WChain}
theorem Wd.empty (W : Wd T H ch) : Wd T H (ch ++ [[]]) := by
  have f : forms (ch ++ [[]]) = forms ch := by simp [forms_concat]
  have f' : forms (WChain.pub (ch ++ [[]])) = forms ch.pub := by rw [forms_pub, f, forms_pub]
  refine ⟨by rw [N4, shown, f']; exact W.1, by rw [N6, f']; exact W.2.1, fun x hx => ?_⟩
  rw [f] at hx
  refine (W.2.2 x hx).imp_right (.imp_right fun C j hj => ?_)
  obtain ⟨ℓ, q, v, a⟩ := C j hj
  have l : ℓ ≤ ch.pub.length := by have := forms_lt hx; simp; omega
  refine ⟨ℓ, q, ?_, fun s hs g hf hb => by rw [F, shown, f']; exact a s hs g hf hb⟩
  rwa [pub_concat, (an_app _ l).1, (an_app _ l).2]
theorem value_le (hT : T.Ok) {N : Full Nat} {fs} (c : Clean H (calls T H ch ++ N.calls H fs)) (W : Wd T H ch)
    (m : ∀ x ∈ forms ch, x.2.eff.vb.natAbs ≤ T.P.M) (l : Leaf ch.pub (N.cm H)) : N.v ≤ T.P.M := by
  obtain ⟨G, i, g⟩ := transfer c
  have W := (chain_loc (ag_append.1 g).1).wd W
  rw [← (Full.loc (ag_append.1 g).2).cm] at l
  obtain ⟨⟨h, Y⟩, hx, t⟩ := mem_made.1 (((W.base hT i).leaf_iff i).1 l)
  show (N.tri G).v ≤ _
  rcases W.ring hx with ⟨κ, v, -, e⟩ | R
  · have := m _ hx; dsimp only at e this t; generalize Y.eff.id = a at e; subst e
    rw [List.mem_singleton.1 t]; show v ≤ _; simpa [mint] using this
  rcases List.mem_append.1 t with t | t
  · obtain ⟨j, hj, t⟩ := mem_Youts.1 t
    obtain ⟨_, _, _, t, _⟩ := Cell.mem_outs.1 t
    exact (R.2 j hj).2.2.2.2.1.1 _ t
  · rw [List.mem_singleton.1 t]; exact (Nat.sub_le ..).trans (R.last (hT.at _)).2.2.1
theorem Table.Sound.le (hT : T.Ok) (hs : T.Sound) {r h} (m : r ∈ T.rows) (f : r.first ≤ h) :
    r.tmax ≤ (T.row h).tmax := by
  have m := (List.mem_filter (p := fun r : Row => r.first ≤ h)).2 ⟨m, decide_eq_true f⟩
  have p := hs.rise.filter (·.first ≤ h)
  rw [Table.row]; generalize List.filter _ _ = l at m p
  rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
  · cases m
  rw [List.concat_eq_append] at *; rw [List.getLastD_concat]
  exact (List.mem_append.1 m).elim (fun m => (List.pairwise_append.1 p).2.2 _ m _ (.head _))
    fun m => List.mem_singleton.1 m ▸ le_rfl
theorem sweep_ok (hT : T.Ok) (hs : T.Sound) {h k N} (nz : h ≠ 0) (v : N.v ≤ T.P.M)
    (pk : N.pk = ((O.A.keys H).full H k N).pk H) (en : O.Enrolled T H S h) : (O.sweep T h k N).Ok T H S Q := by
  obtain ⟨⟨r, m, f, t⟩, t1, sg, z⟩ := en
  have t := t.trans (hs.le hT m f)
  have C : 0 < (T.row h).C := (hT.at h).C
  obtain ⟨s1, s2, -, s4, s5⟩ := hs.row _ (hT.row h).1
  have n := Order.req_n (H := H) (O := O.sweep T h k N) C
  have c : (O.sweep T h k N).c ≤ (T.row h).nmax / (T.row h).C :=
    max_le (Nat.zero_le _) (max_le (le_ceil C s4) (le_ceil s1 (t.trans s2)))
  have b : (T.row h).C * (O.sweep T h k N).c ≤ (T.row h).nmax := (Nat.mul_le_mul_left _ c).trans (Nat.mul_div_le ..)
  refine ⟨(hT.row h).1, ⟨by simp [Order.req, Order.sweep, Req.n], n.le.trans b, Nat.zero_le _, List.forall_mem_singleton.2 v,
    List.forall_mem_cons.2 ⟨v, fun x m => List.eq_of_mem_replicate m ▸ Nat.zero_le _⟩, le_rfl, Nat.zero_le _,
    List.nodup_singleton _, List.forall_mem_singleton.2 pk, by simp [Order.req, Order.sweep], .inl nofun⟩,
    ⟨t1, t⟩, .inl nz, sg, fun _ a _ a' => z _ (a.trans_le b) _ (a'.trans_le b), ?_, nofun⟩
  show (T.row h).vers.headD 0 ∈ (T.row h).vers
  generalize (T.row h).vers = l at s5; cases l; exacts [absurd rfl s5, .head _]
theorem defaults (hT : T.Ok) (c : Chain) (g : 56 < T.P.E - T.P.L) {tip h} (t : 18 ≤ tip) : let ℓ := 8 * ((tip - 10) / 8)
    tip ≤ h → h ≤ ℓ + 56 → (ℓ ≤ h ∧ h < (ep T.P ℓ + 2) * T.P.E) ∧
      ∃ ls, ls.length ≤ 1 ∧ Lifts T H (an T H c ℓ) ls (an T H c (16 * (h / 16))) := by
  intro ℓ a b
  have hh : ℓ + (T.P.E - T.P.L) ≤ (ep T.P ℓ + 2) * T.P.E := heights (hT.at 0) ℓ
  refine ⟨by omega, ?_⟩
  rcases (show ℓ ≤ 16 * (h / 16) by omega).lt_or_eq with l | l
  · exact ⟨[_], le_rfl, lift_exists hT l ((ep_le (Nat.mul_div_le ..)).trans
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (show h < (ep T.P ℓ + 2) * T.P.E by omega))))⟩
  · exact ⟨[], Nat.zero_le _, congrArg _ l⟩
end PrunedLedger.M
