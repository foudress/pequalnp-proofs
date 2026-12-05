import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147875_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147875_aux

theorem PEqualNP.Outside.L_meta_147875 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472556787426721791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147875_aux.witness, PEqualNP.Outside.L_meta_147875_aux.basis, by decide, ?_⟩
  decide +kernel
