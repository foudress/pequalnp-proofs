import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139550_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139550_aux

theorem PEqualNP.Outside.L_meta_139550 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5835065303242526970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139550_aux.witness, PEqualNP.Outside.L_meta_139550_aux.basis, by decide, ?_⟩
  decide +kernel
