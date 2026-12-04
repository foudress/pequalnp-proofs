import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147199_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [11, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147199_aux

theorem PEqualNP.Outside.L_meta_147199 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070846283520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147199_aux.witness, PEqualNP.Outside.L_meta_147199_aux.basis, by decide, ?_⟩
  decide +kernel
