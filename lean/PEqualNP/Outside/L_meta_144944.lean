import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144944_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144944_aux

theorem PEqualNP.Outside.L_meta_144944 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882640337530606 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144944_aux.witness, PEqualNP.Outside.L_meta_144944_aux.basis, by decide, ?_⟩
  decide +kernel
