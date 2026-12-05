import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167780_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167780_aux

theorem PEqualNP.Outside.L_meta_167780 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932724923236352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167780_aux.witness, PEqualNP.Outside.L_meta_167780_aux.basis, by decide, ?_⟩
  decide +kernel
