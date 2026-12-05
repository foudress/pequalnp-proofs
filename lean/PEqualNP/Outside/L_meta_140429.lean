import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140429_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140429_aux

theorem PEqualNP.Outside.L_meta_140429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313184914850047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140429_aux.witness, PEqualNP.Outside.L_meta_140429_aux.basis, by decide, ?_⟩
  decide +kernel
