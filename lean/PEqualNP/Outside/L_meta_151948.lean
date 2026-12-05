import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151948_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151948_aux

theorem PEqualNP.Outside.L_meta_151948 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835058059577065472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151948_aux.witness, PEqualNP.Outside.L_meta_151948_aux.basis, by decide, ?_⟩
  decide +kernel
