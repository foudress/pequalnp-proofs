import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167743_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167743_aux

theorem PEqualNP.Outside.L_meta_167743 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085042178727016970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167743_aux.witness, PEqualNP.Outside.L_meta_167743_aux.basis, by decide, ?_⟩
  decide +kernel
