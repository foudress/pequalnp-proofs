import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148957_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148957_aux

theorem PEqualNP.Outside.L_meta_148957 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777201392975872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148957_aux.witness, PEqualNP.Outside.L_meta_148957_aux.basis, by decide, ?_⟩
  decide +kernel
