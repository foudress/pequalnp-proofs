import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168658_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168658_aux

theorem PEqualNP.Outside.L_meta_168658 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17509995351216488448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168658_aux.witness, PEqualNP.Outside.L_meta_168658_aux.basis, by decide, ?_⟩
  decide +kernel
