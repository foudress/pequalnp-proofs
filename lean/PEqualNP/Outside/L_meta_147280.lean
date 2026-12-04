import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147280_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147280_aux

theorem PEqualNP.Outside.L_meta_147280 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293875349687431168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147280_aux.witness, PEqualNP.Outside.L_meta_147280_aux.basis, by decide, ?_⟩
  decide +kernel
