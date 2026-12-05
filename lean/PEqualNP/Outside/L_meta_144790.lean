import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144790_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144790_aux

theorem PEqualNP.Outside.L_meta_144790 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (143833713132634112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144790_aux.witness, PEqualNP.Outside.L_meta_144790_aux.basis, by decide, ?_⟩
  decide +kernel
