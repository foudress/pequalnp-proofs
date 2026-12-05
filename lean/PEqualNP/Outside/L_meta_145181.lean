import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145181_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145181_aux

theorem PEqualNP.Outside.L_meta_145181 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446497924838793248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145181_aux.witness, PEqualNP.Outside.L_meta_145181_aux.basis, by decide, ?_⟩
  decide +kernel
