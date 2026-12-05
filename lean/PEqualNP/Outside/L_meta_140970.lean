import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140970_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140970_aux

theorem PEqualNP.Outside.L_meta_140970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135747465198 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140970_aux.witness, PEqualNP.Outside.L_meta_140970_aux.basis, by decide, ?_⟩
  decide +kernel
