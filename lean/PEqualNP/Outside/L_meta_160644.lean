import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160644_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 6]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160644_aux

theorem PEqualNP.Outside.L_meta_160644 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929756425779281715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160644_aux.witness, PEqualNP.Outside.L_meta_160644_aux.basis, by decide, ?_⟩
  decide +kernel
