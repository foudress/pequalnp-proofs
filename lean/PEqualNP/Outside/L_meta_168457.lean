import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168457_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168457_aux

theorem PEqualNP.Outside.L_meta_168457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987177248027115520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168457_aux.witness, PEqualNP.Outside.L_meta_168457_aux.basis, by decide, ?_⟩
  decide +kernel
