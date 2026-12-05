import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143732_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143732_aux

theorem PEqualNP.Outside.L_meta_143732 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689345502463131648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_143732_aux.witness, PEqualNP.Outside.L_meta_143732_aux.basis, by decide, ?_⟩
  decide +kernel
