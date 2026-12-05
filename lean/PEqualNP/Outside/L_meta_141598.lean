import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141598_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141598_aux

theorem PEqualNP.Outside.L_meta_141598 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446497920543883264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141598_aux.witness, PEqualNP.Outside.L_meta_141598_aux.basis, by decide, ?_⟩
  decide +kernel
