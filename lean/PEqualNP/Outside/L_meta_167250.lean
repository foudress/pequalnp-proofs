import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167250_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167250_aux

theorem PEqualNP.Outside.L_meta_167250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17718556905651369376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167250_aux.witness, PEqualNP.Outside.L_meta_167250_aux.basis, by decide, ?_⟩
  decide +kernel
