import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144630_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144630_aux

theorem PEqualNP.Outside.L_meta_144630 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814741901585 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144630_aux.witness, PEqualNP.Outside.L_meta_144630_aux.basis, by decide, ?_⟩
  decide +kernel
