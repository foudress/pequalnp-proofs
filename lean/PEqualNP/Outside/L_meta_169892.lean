import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169892_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169892_aux

theorem PEqualNP.Outside.L_meta_169892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18764712129280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169892_aux.witness, PEqualNP.Outside.L_meta_169892_aux.basis, by decide, ?_⟩
  decide +kernel
