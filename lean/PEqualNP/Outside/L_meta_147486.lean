import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147486_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147486_aux

theorem PEqualNP.Outside.L_meta_147486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629700420170678272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147486_aux.witness, PEqualNP.Outside.L_meta_147486_aux.basis, by decide, ?_⟩
  decide +kernel
