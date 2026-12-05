import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141089_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141089_aux

theorem PEqualNP.Outside.L_meta_141089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743803126611967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_141089_aux.witness, PEqualNP.Outside.L_meta_141089_aux.basis, by decide, ?_⟩
  decide +kernel
