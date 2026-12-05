import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171366_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171366_aux

theorem PEqualNP.Outside.L_meta_171366 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15408456815049307637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171366_aux.witness, PEqualNP.Outside.L_meta_171366_aux.basis, by decide, ?_⟩
  decide +kernel
