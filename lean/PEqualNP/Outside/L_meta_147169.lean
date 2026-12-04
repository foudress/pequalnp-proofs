import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147169_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147169_aux

theorem PEqualNP.Outside.L_meta_147169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17370930443134824755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147169_aux.witness, PEqualNP.Outside.L_meta_147169_aux.basis, by decide, ?_⟩
  decide +kernel
