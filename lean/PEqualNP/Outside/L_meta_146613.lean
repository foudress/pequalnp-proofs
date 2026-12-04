import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146613_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146613_aux

theorem PEqualNP.Outside.L_meta_146613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723540808011778184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146613_aux.witness, PEqualNP.Outside.L_meta_146613_aux.basis, by decide, ?_⟩
  decide +kernel
