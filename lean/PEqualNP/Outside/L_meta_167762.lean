import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167762_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167762_aux

theorem PEqualNP.Outside.L_meta_167762 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (186916976730624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167762_aux.witness, PEqualNP.Outside.L_meta_167762_aux.basis, by decide, ?_⟩
  decide +kernel
