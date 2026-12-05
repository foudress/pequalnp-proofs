import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161612_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161612_aux

theorem PEqualNP.Outside.L_meta_161612 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084539638069985277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_161612_aux.witness, PEqualNP.Outside.L_meta_161612_aux.basis, by decide, ?_⟩
  decide +kernel
