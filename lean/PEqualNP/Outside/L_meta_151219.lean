import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151219_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151219_aux

theorem PEqualNP.Outside.L_meta_151219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070488342528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151219_aux.witness, PEqualNP.Outside.L_meta_151219_aux.basis, by decide, ?_⟩
  decide +kernel
