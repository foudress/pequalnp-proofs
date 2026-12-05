import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160430_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160430_aux

theorem PEqualNP.Outside.L_meta_160430 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4679311413463761136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160430_aux.witness, PEqualNP.Outside.L_meta_160430_aux.basis, by decide, ?_⟩
  decide +kernel
