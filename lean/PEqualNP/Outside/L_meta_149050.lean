import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149050_aux

theorem PEqualNP.Outside.L_meta_149050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924971278159598848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149050_aux.witness, PEqualNP.Outside.L_meta_149050_aux.basis, by decide, ?_⟩
  decide +kernel
