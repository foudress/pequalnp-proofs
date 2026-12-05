import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151241_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151241_aux

theorem PEqualNP.Outside.L_meta_151241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421719882694656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151241_aux.witness, PEqualNP.Outside.L_meta_151241_aux.basis, by decide, ?_⟩
  decide +kernel
