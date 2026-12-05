import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170713_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170713_aux

theorem PEqualNP.Outside.L_meta_170713 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398705676538941713 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170713_aux.witness, PEqualNP.Outside.L_meta_170713_aux.basis, by decide, ?_⟩
  decide +kernel
