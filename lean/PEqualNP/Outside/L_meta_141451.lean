import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141451_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141451_aux

theorem PEqualNP.Outside.L_meta_141451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297827174859844266 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141451_aux.witness, PEqualNP.Outside.L_meta_141451_aux.basis, by decide, ?_⟩
  decide +kernel
