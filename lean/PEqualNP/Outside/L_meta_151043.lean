import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151043_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151043_aux

theorem PEqualNP.Outside.L_meta_151043 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18425351649048657715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151043_aux.witness, PEqualNP.Outside.L_meta_151043_aux.basis, by decide, ?_⟩
  decide +kernel
