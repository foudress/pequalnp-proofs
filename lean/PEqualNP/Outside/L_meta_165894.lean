import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165894_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165894_aux

theorem PEqualNP.Outside.L_meta_165894 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924774656276226272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165894_aux.witness, PEqualNP.Outside.L_meta_165894_aux.basis, by decide, ?_⟩
  decide +kernel
