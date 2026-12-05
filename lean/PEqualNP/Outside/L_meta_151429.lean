import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151429_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151429_aux

theorem PEqualNP.Outside.L_meta_151429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757430579498623136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151429_aux.witness, PEqualNP.Outside.L_meta_151429_aux.basis, by decide, ?_⟩
  decide +kernel
