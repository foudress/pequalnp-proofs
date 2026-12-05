import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158384_aux

theorem PEqualNP.Outside.L_meta_158384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148821232742563840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158384_aux.witness, PEqualNP.Outside.L_meta_158384_aux.basis, by decide, ?_⟩
  decide +kernel
