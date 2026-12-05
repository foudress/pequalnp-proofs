import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142631_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142631_aux

theorem PEqualNP.Outside.L_meta_142631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526583421813915648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_142631_aux.witness, PEqualNP.Outside.L_meta_142631_aux.basis, by decide, ?_⟩
  decide +kernel
